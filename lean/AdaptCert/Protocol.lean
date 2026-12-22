import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import AdaptCert.Bretz
import AdaptCert.AdaptiveClosure
import AdaptCert.InverseNormal
import AdaptCert.GroupSeq
import AdaptCert.Simes
import AdaptCert.Dunnett
import AdaptCert.Fisher
import AdaptCert.PClud
import AdaptCert.Counterexamples

/-!
# AdaptCert.Protocol

A typed DSL for two-stage adaptive-trial protocols, a decidable checker, and soundness theorems
tying a `CERTIFIED` verdict to a type I error bound over every realization the protocol admits.

## Design principle
The realization type is **indexed by the protocol** (`InvNormalRealization P`,
`FisherRealization P`): every check the checker performs changes the set of admissible
realizations, and the soundness proofs consume **every** component of the specification
`Protocol.Sound` (`checkProtocol_eq_nil_iff`). If a check fails, the realization type admits
exactly the behaviour the check rules out; for two checks this is proved
(`flow_check_necessary`, `cutoff_check_necessary`).

## DSL (`Protocol m`)
* `alpha`; a `ClosureSpec` (`graph s`: intersection weights `(stateOf s J).w`; `explicit tests`:
  declared local weighted-Bonferroni tests, checked for coverage of every nonempty intersection
  and for a valid budget; `coPrimary`: all hypotheses are rejected together or none; `simes`:
  closed Simes test; `dunnett ρ crits`: closed equicorrelated Dunnett test); a `Combination`
  (`inverseNormal` with a `WeightSpec`: `fixed t`, the information fraction with weights
  `√t, √(1−t)`, or `interimChoice opts`; or Bauer–Köhne `fisher α₁ α₀ c`); declared `cohorts`
  with `interimReads` (the stage-1 data) and `stage2Uses`; `adaptations : List AdaptKind`; a
  per-hypothesis `stage1Cutoff`; the `stage2Mode` (`cohorts` or `logrankIncrements`); and an
  `interimEfficacyStop` specification (none, unspecified, or explicit group-sequential
  boundaries).

## Checker
`checkProtocol P : List Violation` is empty iff `Protocol.Sound P`. Every `Violation` carries the
name of the Lean theorem justifying it (`Violation.witness`): a necessity theorem or
counterexample showing inflation when the condition fails, or the theorem whose hypothesis it is.
`Violation.basis` says which: `counterexample` (a proved inflation), `condition_unmet` (a
sufficient condition of a soundness theorem fails; no inflation is proved), `unsupported` (outside
the formalized fragment) or `invalid_specification` (an ill-formed protocol).

## Semantics and what is trusted
A realization is a probability space of stage-1 data, an arbitrary measurable interim rule
`d : Ω₁ → D`, a stage-2 law `ν : Kernel D Ω₂` for the data of the cohorts **not** read at the
interim (assumption `cohort_independence`: it depends on stage 1 only through the design),
per-design statistics, and null laws. The *declared* data flow (`interimReads`, `stage2Uses`,
`stage1Cutoff`) is the one trusted declaration (`declared_dataflow`): the checker audits its
consistency, not its truth. The adaptation kinds `sampleSize`, `dropArms`, `enrich` and
`allocationRatio` are covered by the arbitrary `d`, `ν` and `keep` and are not (and cannot be)
checked; `reallocate` changes the semantics (see `InvNormalRealization.cep`).

## Soundness theorems
* `protocol_sound_invNormal`: inverse-normal combination, `m` hypotheses, closed testing with a
  weighted-Bonferroni closure (`graph`, `explicit`, `coPrimary`), with or without reallocation.
* `protocol_sound_invNormal_subset`, `protocol_sound_invNormal_graph`: any procedure whose
  rejections are among those of the closed test; the graphical procedure itself.
* `protocol_sound_invNormal_gs`: two-stage group-sequential boundaries with interim efficacy
  stopping.
* `protocol_sound_invNormal_simes`: closed Simes closure, under PRDS of the combined p-values.
* `protocol_sound_invNormal_dunnett`: closed equicorrelated Dunnett closure, under the Dunnett
  bound for the combined statistics.
* `protocol_sound_fisher`: Bauer–Köhne, one hypothesis.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace AdaptCert

/-! ### A decidable rational upper bound on `log` -/

/-- **Topsøe-type upper bound** `log (1 + t) ≤ t (6 + t) / (6 + 4 t)` for `t ≥ 0`. Proved by
    monotonicity of `f t = t (6 + t) / (6 + 4 t) − log (1 + t)`: `f 0 = 0` and
    `f' t = 4 t³ / ((6 + 4 t)² (1 + t)) ≥ 0`. -/
theorem log_one_add_le_topsoe {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t * (6 + t) / (6 + 4 * t) := by
  set f : ℝ → ℝ := fun t => t * (6 + t) / (6 + 4 * t) - Real.log (1 + t) with hf
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f
      (((1 * (6 + x) + x * 1) * (6 + 4 * x) - x * (6 + x) * 4) / (6 + 4 * x) ^ 2 -
        1 / (1 + x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun x : ℝ => x * (6 + x)) (1 * (6 + x) + x * 1) x :=
      (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_add 6)
    have h2 : HasDerivAt (fun x : ℝ => 6 + 4 * x) 4 x := by
      simpa using ((hasDerivAt_id' x).const_mul 4).const_add 6
    have h3 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x :=
      ((hasDerivAt_id' x).const_add 1).log (by linarith)
    exact (h1.div h2 (by linarith)).sub h3
  have hmono : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (hd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      rw [(hd x hx'.le).deriv]
      have : ((1 * (6 + x) + x * 1) * (6 + 4 * x) - x * (6 + x) * 4) / (6 + 4 * x) ^ 2 -
          1 / (1 + x) = 4 * x ^ 3 / ((6 + 4 * x) ^ 2 * (1 + x)) := by
        field_simp
        ring
      rw [this]
      positivity
  have h0 : f 0 = 0 := by simp [hf]
  have := hmono (show (0 : ℝ) ∈ Ici 0 from Set.mem_Ici.2 le_rfl) (show t ∈ Ici 0 from ht) ht
  rw [h0] at this
  simp only [hf] at this
  linarith

/-- Rational upper bound `log 2 < 0.6931471808` (`Real.log_two_lt_d9`). -/
def log2Upper : ℚ := 6931471808 / 10000000000

theorem log_two_le_log2Upper : Real.log 2 ≤ (log2Upper : ℝ) := by
  have := Real.log_two_lt_d9
  have h : (log2Upper : ℝ) = 0.6931471808 := by unfold log2Upper; push_cast; norm_num
  rw [h]; exact this.le

/-- Upper bound on `log x` given a range-reduction exponent `k`: `x = 2^k y`,
    `log x = k log 2 + log y`, with `log 2 ≤ log2Upper` and the Topsøe bound on `log y`
    (`y ≥ 1` iff `2^k ≤ x`). Tight when `y ∈ [1, 2)`. -/
def logUpperK (k : ℕ) (x : ℚ) : ℚ :=
  (k : ℚ) * log2Upper + (x / 2 ^ k - 1) * (x / 2 ^ k + 5) / (4 * (x / 2 ^ k) + 2)

theorem log_le_logUpperK {k : ℕ} {x : ℚ} (h : (2 : ℚ) ^ k ≤ x) :
    Real.log (x : ℝ) ≤ (logUpperK k x : ℝ) := by
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  have h' : (2 : ℝ) ^ k ≤ x := by exact_mod_cast h
  set y : ℝ := (x : ℝ) / 2 ^ k with hy
  have hy1 : 1 ≤ y := (one_le_div hpos).2 h'
  have hxy : (x : ℝ) = 2 ^ k * y := by rw [hy]; field_simp
  have hylog : Real.log y ≤ (y - 1) * (y + 5) / (4 * y + 2) := by
    have := log_one_add_le_topsoe (t := y - 1) (by linarith)
    have e1 : 1 + (y - 1) = y := by ring
    have e2 : (y - 1) * (6 + (y - 1)) / (6 + 4 * (y - 1)) = (y - 1) * (y + 5) / (4 * y + 2) := by
      congr 1 <;> ring
    rwa [e1, e2] at this
  have hlog : Real.log (x : ℝ) = k * Real.log 2 + Real.log y := by
    rw [hxy, Real.log_mul (by positivity) (by linarith), Real.log_pow]
  have hk : (k : ℝ) * Real.log 2 ≤ k * (log2Upper : ℝ) :=
    mul_le_mul_of_nonneg_left log_two_le_log2Upper (Nat.cast_nonneg k)
  have hcast : (logUpperK k x : ℝ) =
      k * (log2Upper : ℝ) + (y - 1) * (y + 5) / (4 * y + 2) := by
    unfold logUpperK; rw [hy]; push_cast; ring
  rw [hcast, hlog]
  linarith

/-- Decidable rational upper bound on `log x` for `x ≥ 1`: reduce by the largest power of two
    `2^k ≤ ⌊x⌋`, then apply `logUpperK`. Exceeds `log x` by at most
    `0.7 − log 2 + k (0.6931471808 − log 2)`, below `0.0069` for `x < 2^100000`. -/
def logUpper (x : ℚ) : ℚ := logUpperK (Nat.log 2 ⌊x⌋₊) x

/-- **Soundness of `logUpper`.** -/
theorem log_le_logUpper {x : ℚ} (hx : 1 ≤ x) : Real.log (x : ℝ) ≤ (logUpper x : ℝ) := by
  apply log_le_logUpperK
  have hfl : ⌊x⌋₊ ≠ 0 := (Nat.floor_pos.2 hx).ne'
  calc (2 : ℚ) ^ Nat.log 2 ⌊x⌋₊ = ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ) : ℚ) := by push_cast; rfl
    _ ≤ (⌊x⌋₊ : ℚ) := by exact_mod_cast Nat.pow_log_le_self 2 hfl
    _ ≤ x := Nat.floor_le (by linarith)

/-! ### The DSL -/

/-- How the inverse-normal weights are chosen. The weights are `w₁ = √t`, `w₂ = √(1 − t)` for an
    information fraction `t`, so that `w₁² + w₂² = 1` holds by construction (`0 ≤ t ≤ 1`). -/
inductive WeightSpec
  /-- A prespecified information fraction `t` (equal weights: `t = 1/2`; Cui–Hung–Wang:
      `t = n₁ / N`). -/
  | fixed (t : ℚ)
  /-- The information fraction is chosen at the interim, from stage-1 data, among `opts`. -/
  | interimChoice (opts : List ℚ)
  deriving DecidableEq, Repr

/-- Two-stage combination rule. -/
inductive Combination
  /-- Inverse-normal combination `√t Z₁ + √(1−t) Z₂` (Lehmacher–Wassmer, Cui–Hung–Wang). -/
  | inverseNormal (w : WeightSpec)
  /-- Bauer–Köhne Fisher product test with early stopping at `α₁` (efficacy) and `α₀` (futility)
      and Fisher critical value `c`; single hypothesis only. -/
  | fisher (α₁ α₀ c : ℚ)
  deriving Repr

/-- How the family of intersection hypotheses is tested. -/
inductive ClosureSpec (m : ℕ)
  /-- Intersection weights from the graph `s`: `H_J` is tested with weights `(stateOf s J).w`. -/
  | graph (s : State m)
  /-- Declared local weighted-Bonferroni tests `(J, w)`: `H_J` is tested with weights `w`. The
      first entry whose set is `J` is the test of `H_J`. -/
  | explicit (tests : List (Finset (Fin m) × (Fin m → ℚ)))
  /-- **Co-primary (intersection–union) claim.** All hypotheses are rejected together iff every
      p-value is at most `alpha`; nothing is rejected otherwise ("all must win"). As a closed
      test its local test of every `H_J` is `{p_j ≤ alpha for all j}`. -/
  | coPrimary
  /-- **Closed Simes intersection test** (Simes 1986; Hommel 1988 for `m = 2`). Each nonempty
      intersection `H_J` is rejected iff `∃ r ∈ {1, …, |J|}` with at least `r` p-values in `J`
      at most `(r / |J|) · alpha`. Controls strong FWER under PRDS (`adaptive_simes_closed_fwer_le`). -/
  | simes
  /-- **Closed equicorrelated Dunnett intersection test** (Dunnett 1955). Each nonempty
      intersection `H_J` of size `k = |J|` is rejected iff `max_{j ∈ J} Z_j ≥ d_k`, where `ρ` is
      the common correlation (`0 < ρ < 1`) and `crits` supplies `(k, d_k)` for every `1 ≤ k ≤ m`
      with `Dunnett.dunnettUpperBound k ρ d_k ≤ alpha`. -/
  | dunnett (ρ : ℚ) (crits : List (ℕ × ℚ))

/-- Interim efficacy stopping specification for a two-stage protocol. -/
inductive InterimEfficacySpec
  /-- No interim efficacy stop (final rejection only, or Bauer–Köhne's `p₁ ≤ α₁`). -/
  | none
  /-- Interim efficacy stop declared without explicit critical boundaries (e.g. unposted boundary). -/
  | unspecified
  /-- Explicit two-stage group-sequential boundaries `(w, c₁, c₂)` for each nonzero local weight `w`
      assigned by the closure: hypothesis `j` rejects at the interim if `Z₁ ≥ c₁` or at the final
      analysis if `√t Z₁ + √(1 − t) Z₂ ≥ c₂`, checked via `GroupSeq.gsUpperBound t c₁ c₂ ≤ w · α`. -/
  | boundaries (entries : List (ℚ × ℚ × ℚ))
  deriving DecidableEq, Repr

/-- Kinds of interim adaptation a protocol declares. `sampleSize`, `dropArms`, `enrich` and
    `allocationRatio` (a change of the treatment randomization ratio or dose levels of the
    stage-2 patients) are covered by the arbitrary measurable interim rule `d`, the arbitrary
    design space and the arbitrary `keep` function of every realization, so they change no
    hypothesis of the soundness theorems and are not checked. `reallocate` (adaptive
    reallocation of the *multiplicity weights / conditional error* at the interim,
    Klinglmüller–Posch–König; not a change of the randomization ratio) changes the semantics:
    the local tests of the realization are decided at the interim and are only constrained by
    the conditional error principle (`InvNormalRealization.cep`). -/
inductive AdaptKind
  | sampleSize | dropArms | enrich | allocationRatio | reallocate
  deriving DecidableEq, Repr

/-- Where the analysis cut-off of a hypothesis' stage-1 statistic is set. -/
inductive Cutoff
  /-- The stage-1 statistic is computed from data up to a cut-off fixed before the interim
      (for time-to-event endpoints: a pre-fixed end of stage-1 follow-up), so it is a fixed
      function of the stage-1 data and does not depend on the interim decision. -/
  | prefixed
  /-- The cut-off depends on the interim design (e.g. follow-up of stage-1 patients until the end
      of the adaptively extended trial, patient-wise separation without a pre-fixed end of
      first-stage follow-up; Jenkins, Stone & Jennison 2011; Magirr et al. 2016). -/
  | afterInterim
  deriving DecidableEq, Repr

/-- How the stage-2 statistics relate to the data read at the interim. -/
inductive Stage2Mode
  /-- The stage-2 statistics are computed from the cohorts `stage2Uses`, which must be disjoint
      from the cohorts `interimReads` the interim decision reads (patient-wise separation). -/
  | cohorts
  /-- **Event-driven designs.** The stage-2 statistic is the increment of the log-rank (score)
      statistic over *all* patients, including those whose data the interim read (Wassmer 2006;
      Shen & Cai 2003). It is valid by the independent-increments property **only if** the
      interim decision depends on the data through the interim log-rank statistics alone
      (`decisionUsesOnlyInterimStats`; Bauer & Posch 2004, Magirr et al. 2016). -/
  | logrankIncrements (decisionUsesOnlyInterimStats : Bool)
  deriving DecidableEq, Repr

/-- A two-stage adaptive protocol over `m` hypotheses; all numbers are exact rationals. -/
structure Protocol (m : ℕ) where
  alpha : ℚ
  closure : ClosureSpec m
  combination : Combination
  /-- Declared cohort ids. Every cohort referenced below must be declared. -/
  cohorts : List String
  /-- Cohorts whose data the interim decision reads, i.e. the stage-1 data `Ω₁`; the stage-1
      statistics are computed from them. -/
  interimReads : List String
  /-- Cohorts whose data enter the stage-2 statistics. -/
  stage2Uses : List String
  adaptations : List AdaptKind
  /-- Analysis cut-off of the stage-1 statistic of each hypothesis. -/
  stage1Cutoff : Fin m → Cutoff
  /-- How the stage-2 statistics relate to the interim data (default: disjoint cohorts). -/
  stage2Mode : Stage2Mode := .cohorts
  /-- Interim efficacy stopping rule (default: `none`). -/
  interimEfficacyStop : InterimEfficacySpec := .none

variable {m : ℕ}

/-- Bonferroni weights dominating the co-primary local test of `H_J`: weight `1` on the
    smallest index of `J`. -/
def coPrimaryW (J : Finset (Fin m)) (j : Fin m) : ℚ :=
  if J.min = (j : WithTop (Fin m)) then 1 else 0

/-- The (optional) weights of the intersection hypothesis `H_J` under a closure specification:
    `none` if `H_J` has no declared test. For a co-primary claim these are the weights of a
    weighted-Bonferroni test whose rejection region contains the co-primary local test. -/
def ClosureSpec.weights : ClosureSpec m → Finset (Fin m) → Option (Fin m → ℚ)
  | .graph s, J => some (stateOf s J).w
  | .explicit tests, J => (tests.find? fun e => decide (e.1 = J)).map (·.2)
  | .coPrimary, J => some (coPrimaryW J)
  | .simes, _ => Option.none
  | .dunnett _ _, _ => Option.none

def ClosureSpec.isCoPrimary : ClosureSpec m → Bool
  | .coPrimary => true
  | _ => false

def ClosureSpec.isBonfLike : ClosureSpec m → Bool
  | .graph _ | .explicit _ | .coPrimary => true
  | .simes | .dunnett _ _ => false

/-- Total weight of the full intersection hypothesis `H_{1..m}` (`0` if it is untested). For
    `m = 1` it is the weight of the single hypothesis. -/
def ClosureSpec.mass (cl : ClosureSpec m) : ℚ :=
  match cl.weights Finset.univ with
  | some w => ∑ i, w i
  | none => 0

/-- Declarative condition on the closure. Graph: certified (`Commutes`, `Mono`, `Budget`).
    Explicit: **coverage** (every nonempty intersection has a declared test) and **budget** (each
    declared test has nonnegative weights summing to at most one). Simes: always well-formed
    (PRDS is a realization assumption). Dunnett: `0 < ρ < 1` and a positive critical value `d_k`
    for every intersection size `1 ≤ k ≤ m`. -/
def ClosureSpec.Ok : ClosureSpec m → Prop
  | .graph s => certifyFast s = true
  | .explicit tests =>
    (∀ J : Finset (Fin m), J.Nonempty → ∃ e ∈ tests, e.1 = J) ∧
    ∀ e ∈ tests, (∀ j ∈ e.1, 0 ≤ e.2 j) ∧ ∑ j ∈ e.1, e.2 j ≤ 1
  | .coPrimary => True
  | .simes => True
  | .dunnett ρ crits =>
    0 < ρ ∧ ρ < 1 ∧
      ∀ k : Fin m, ∃ e ∈ crits, e.1 = k.1 + 1 ∧ 0 < e.2

instance (cl : ClosureSpec m) : Decidable cl.Ok := by
  cases cl <;> unfold ClosureSpec.Ok <;> infer_instance

/-- Every nonempty intersection of an accepted Bonferroni-like closure has declared weights with
    a valid budget. -/
theorem ClosureSpec.weights_spec {cl : ClosureSpec m} (h : cl.Ok) (hb : cl.isBonfLike = true)
    {J : Finset (Fin m)} (hJ : J.Nonempty) :
    ∃ w, cl.weights J = some w ∧ (∀ j ∈ J, 0 ≤ w j) ∧ ∑ j ∈ J, w j ≤ 1 := by
  cases cl with
  | graph s => exact ⟨_, rfl, (certifyFast_sound h).2.2 J⟩
  | explicit tests =>
    obtain ⟨hcov, hbud⟩ := h
    obtain ⟨e, he, heJ⟩ := hcov J hJ
    have hsome : (tests.find? fun e => decide (e.1 = J)).isSome :=
      List.find?_isSome.2 ⟨e, he, by simpa using heJ⟩
    obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hsome
    have hmem := List.mem_of_find?_eq_some he'
    have hpe : e'.1 = J := by simpa using List.find?_some he'
    have := hbud e' hmem
    rw [hpe] at this
    exact ⟨e'.2, by simp [ClosureSpec.weights, he'], this⟩
  | coPrimary =>
    refine ⟨coPrimaryW J, rfl, fun j _ => by unfold coPrimaryW; split_ifs <;> norm_num, ?_⟩
    have hmin : J.min = ((J.min' hJ : Fin m) : WithTop (Fin m)) := (Finset.coe_min' hJ).symm
    simp only [coPrimaryW, hmin, WithTop.coe_inj]
    rw [Finset.sum_ite_eq J (J.min' hJ) (fun _ => (1 : ℚ))]
    simp [Finset.min'_mem]
  | simes => simp [ClosureSpec.isBonfLike] at hb
  | dunnett _ _ => simp [ClosureSpec.isBonfLike] at hb

/-- An information fraction is admissible iff it is prespecified and lies in `[0, 1]`. -/
def WeightSpec.Ok : WeightSpec → Prop
  | .fixed t => 0 ≤ t ∧ t ≤ 1
  | .interimChoice _ => False

instance (w : WeightSpec) : Decidable w.Ok := by
  cases w <;> unfold WeightSpec.Ok <;> infer_instance

/-- The design-level condition on the combination rule. For the Fisher test: single hypothesis,
    parameters `0 < c ≤ α₁ < α₀ ≤ 1`, no interim reallocation, and the decidable budget
    `α₁ + c · logUpper (α₀/α₁) ≤ lvl`, where `lvl = α · (total weight of the full intersection)`
    is the level the closure assigns to the test and `logUpper` is a rational upper bound on
    `log` (`log_le_logUpper`, at most `0.0069` above `log` for `α₀/α₁ < 2^100000`). It is
    **conservative**: a protocol whose exact Bauer–Köhne level `α₁ + c (log α₀ − log α₁)` is
    within `lvl` by less than `c` times the log gap can be rejected. -/
def Combination.Ok (m : ℕ) (lvl : ℚ) (realloc : Bool) : Combination → Prop
  | .inverseNormal w => w.Ok
  | .fisher a₁ a₀ c =>
    m = 1 ∧ (0 < c ∧ c ≤ a₁ ∧ a₁ < a₀ ∧ a₀ ≤ 1) ∧ a₁ + c * logUpper (a₀ / a₁) ≤ lvl ∧
      ¬ realloc = true

instance (m : ℕ) (lvl : ℚ) (realloc : Bool) (c : Combination) :
    Decidable (Combination.Ok m lvl realloc c) := by
  cases c <;> unfold Combination.Ok <;> infer_instance

/-- The protocol declares an interim reallocation of the multiplicity weights. -/
def Protocol.Reallocates (P : Protocol m) : Prop := AdaptKind.reallocate ∈ P.adaptations

instance (P : Protocol m) : Decidable P.Reallocates := by
  unfold Protocol.Reallocates; infer_instance

/-- The protocol declares an adaptation that can drop a hypothesis at the interim (`drop_arms`
    or `enrich`). -/
def Protocol.DropsArms (P : Protocol m) : Prop :=
  AdaptKind.dropArms ∈ P.adaptations ∨ AdaptKind.enrich ∈ P.adaptations

instance (P : Protocol m) : Decidable P.DropsArms := by
  unfold Protocol.DropsArms; infer_instance

/-- The combination condition of a protocol. -/
def Protocol.CombOk (P : Protocol m) : Prop :=
  P.combination.Ok m (P.alpha * P.closure.mass) (decide P.Reallocates)

instance (P : Protocol m) : Decidable P.CombOk := by unfold Protocol.CombOk; infer_instance

/-- **Information flow.** Every referenced cohort is declared, and no cohort that enters a
    stage-2 statistic is read by the interim decision. -/
def Protocol.FlowSeparated (P : Protocol m) : Prop :=
  (∀ c ∈ P.interimReads ++ P.stage2Uses, c ∈ P.cohorts) ∧ ∀ c ∈ P.stage2Uses, c ∉ P.interimReads

instance (P : Protocol m) : Decidable P.FlowSeparated := by
  unfold Protocol.FlowSeparated; infer_instance

def Combination.isInvNormal : Combination → Bool
  | .inverseNormal _ => true
  | .fisher .. => false

/-- **Information flow**, by stage-2 mode. Cohorts: `FlowSeparated`. Log-rank increments: every
    referenced cohort is declared, the interim decision is declared to use only the interim
    log-rank statistics, there is no interim reallocation, and the combination is inverse
    normal (the cases the soundness proof covers). -/
def Protocol.FlowOk (P : Protocol m) : Prop :=
  match P.stage2Mode with
  | .cohorts => P.FlowSeparated
  | .logrankIncrements b =>
    (∀ c ∈ P.interimReads ++ P.stage2Uses, c ∈ P.cohorts) ∧ b = true ∧ ¬ P.Reallocates ∧
      P.combination.isInvNormal = true

instance (P : Protocol m) : Decidable P.FlowOk := by
  unfold Protocol.FlowOk
  cases P.stage2Mode <;> dsimp only <;> infer_instance

/-- The protocol uses stage-wise log-rank increments. -/
def Protocol.Increments (P : Protocol m) : Prop := P.stage2Mode ≠ .cohorts

/-! ### Violations -/

/-- A reason the checker rejects a protocol. -/
inductive Violation
  | alphaOutOfRange
  | graphNotCertified
  /-- An intersection hypothesis (the indices listed) has no declared test. -/
  | closureIncomplete (missing : List ℕ)
  | closureBudgetExceeded
  | dataDependentWeights
  | infoFractionInvalid
  /-- Cohorts that are both read at the interim and used by a stage-2 statistic. -/
  | infoLeak (shared : List String)
  /-- The stage-1 analysis cut-off of hypothesis `i` depends on the interim design. -/
  | stage1CutoffDesignDependent (i : ℕ)
  | unknownCohort (names : List String)
  | fisherMultiHypothesis
  | fisherParamsInvalid
  | fisherBudgetExceeded
  | fisherReallocationUnsupported
  | incrementsDecisionReadsData
  | incrementsReallocationUnsupported
  | incrementsFisherUnsupported
  | interimEfficacyStopUnsupported
  | gsBoundaryMissing
  | gsBoundaryExceedsAlpha
  | nonBonfClosureUnsupported
  | dunnettParamsInvalid
  | dunnettBudgetExceeded
  | simesDroppedArmsUnsupported
  deriving Repr

/-- Stable machine-readable identifier. -/
def Violation.id : Violation → String
  | .alphaOutOfRange => "alpha_out_of_range"
  | .graphNotCertified => "graph_not_certified"
  | .closureIncomplete _ => "closure_incomplete"
  | .closureBudgetExceeded => "closure_budget_exceeded"
  | .dataDependentWeights => "data_dependent_weights"
  | .infoFractionInvalid => "info_fraction_invalid"
  | .infoLeak _ => "info_leak"
  | .stage1CutoffDesignDependent _ => "stage1_cutoff_design_dependent"
  | .unknownCohort _ => "unknown_cohort"
  | .fisherMultiHypothesis => "fisher_multi_hypothesis"
  | .fisherParamsInvalid => "fisher_params_invalid"
  | .fisherBudgetExceeded => "fisher_budget_exceeded"
  | .fisherReallocationUnsupported => "fisher_reallocation_unsupported"
  | .incrementsDecisionReadsData => "increments_decision_reads_data"
  | .incrementsReallocationUnsupported => "increments_reallocation_unsupported"
  | .incrementsFisherUnsupported => "increments_fisher_unsupported"
  | .interimEfficacyStopUnsupported => "interim_efficacy_stop_unsupported"
  | .gsBoundaryMissing => "gs_boundary_missing"
  | .gsBoundaryExceedsAlpha => "gs_boundary_exceeds_alpha"
  | .nonBonfClosureUnsupported => "non_bonf_closure_unsupported"
  | .dunnettParamsInvalid => "dunnett_params_invalid"
  | .dunnettBudgetExceeded => "dunnett_budget_exceeded"
  | .simesDroppedArmsUnsupported => "simes_dropped_arms_unsupported"

def Violation.message : Violation → String
  | .alphaOutOfRange => "the significance level must satisfy 0 < alpha < 1"
  | .graphNotCertified =>
    "the multiplicity graph is not certified (Commutes, Mono and Budget do not all hold), so \
     the weights of some intersection hypothesis can exceed the level"
  | .closureIncomplete missing =>
    s!"the closure is incomplete: the intersection hypothesis over hypotheses {missing} has no \
       declared local test, so it is rejected outright and FWER can inflate"
  | .closureBudgetExceeded =>
    "a declared local test has a negative weight or weights summing to more than 1, so its \
     conditional error budget exceeds the level"
  | .dataDependentWeights =>
    "the information fraction is chosen at the interim from stage-1 data; the combination \
     statistic need not be N(0,1) under the null and the Type I error can inflate"
  | .infoFractionInvalid =>
    "the information fraction t must satisfy 0 <= t <= 1 (weights sqrt t, sqrt (1 - t))"
  | .infoLeak shared =>
    s!"cohorts {shared} are read by the interim decision and also enter a stage-2 statistic; \
       the stage-2 p-values need not be conditionally super-uniform (p-clud can fail)"
  | .stage1CutoffDesignDependent i =>
    s!"the stage-1 analysis cut-off of hypothesis {i} depends on the interim design (e.g. \
       follow-up until the end of the adaptively extended trial), so its stage-1 statistic is \
       not a fixed function of the stage-1 data and its null law need not be N(0,1) (cf. \
       Magirr et al. 2016)"
  | .unknownCohort names =>
    s!"cohorts {names} are referenced by interim_reads or stage2_uses but not declared in \
       cohorts, so the information-flow declaration is incomplete"
  | .fisherMultiHypothesis =>
    "the Bauer-Koehne Fisher test is formalized for a single hypothesis (m = 1) only"
  | .fisherParamsInvalid =>
    "Fisher parameters must satisfy 0 < c <= alpha1 < alpha0 <= 1"
  | .fisherBudgetExceeded =>
    "alpha1 + c * logUpper(alpha0 / alpha1) exceeds the level (alpha times the closure weight \
     of the hypothesis), where logUpper is a rational upper bound on log (within 0.0069 for \
     alpha0 / alpha1 < 2^100000); \
     the Bauer-Koehne level alpha1 + c * (log alpha0 - log alpha1) is not certified to be at \
     most that level"
  | .fisherReallocationUnsupported =>
    "interim reallocation of the multiplicity weights is only formalized for the inverse-normal \
     combination; no conditional error function is derived for the Fisher test"
  | .incrementsDecisionReadsData =>
    "the stage-2 statistics are log-rank increments that include patients the interim has \
     seen, and the interim decision is not declared to depend on the data only through the \
     interim log-rank statistics; if it also uses other data of those patients (secondary \
     endpoints, safety, subgroup or clinical considerations), the increments are not \
     independent of the decision and the Type I error can inflate (Bauer & Posch 2004; \
     Magirr et al. 2016)"
  | .incrementsReallocationUnsupported =>
    "interim reallocation of the multiplicity weights is only formalized when the stage-2 data \
     do not overlap the interim data; with log-rank increments the conditional error given the \
     interim data is not derived"
  | .incrementsFisherUnsupported =>
    "the log-rank increments mode is formalized for the inverse-normal combination only"
  | .interimEfficacyStopUnsupported =>
    "the protocol declares an interim efficacy stop without verifiable two-stage inverse-normal \
     boundaries (or combines it with Fisher, reallocation, increments, or a non-Bonferroni closure)"
  | .gsBoundaryMissing =>
    "a positive local weight assigned by the closure has no matching (c1, c2) boundary entry \
     with c1 > 0 and c2 > 0 in interim_efficacy_stop"
  | .gsBoundaryExceedsAlpha =>
    "the verified bivariate normal upper bound GroupSeq.gsUpperBound(t, c1, c2) exceeds w * alpha \
     for at least one declared group-sequential boundary"
  | .nonBonfClosureUnsupported =>
    "Simes and Dunnett closures are formalized for non-reallocating inverse-normal designs \
     without interim efficacy stopping"
  | .dunnettParamsInvalid =>
    "Dunnett closure requires 0 < rho < 1 and a positive critical value d_k for every intersection \
     size 1 <= k <= m"
  | .dunnettBudgetExceeded =>
    "the verified Dunnett upper bound Dunnett.dunnettUpperBound(k, rho, d_k) exceeds alpha for \
     at least one intersection size k"
  | .simesDroppedArmsUnsupported =>
    "the Simes closure is formalized without dropped hypotheses: its PRDS premise requires every \
     true-null p-value to be exactly U[0,1], which the p-value 1 of a dropped arm (drop_arms or \
     enrich) is not"

/-- Name of the Lean theorem justifying the violation: the counterexample showing inflation, or
    the theorem whose hypothesis the protocol fails to meet. -/
def Violation.witness : Violation → String
  | .alphaOutOfRange => "AdaptCert.fwer_le"
  | .graphNotCertified => "AdaptCert.certifyFast_sound"
  | .closureIncomplete _ => "AdaptCert.protocol_sound_invNormal"
  | .closureBudgetExceeded => "AdaptCert.omitClosure_fwer_inflates"
  | .dataDependentWeights => "AdaptCert.dataDependentWeights_inflates"
  | .infoFractionInvalid => "AdaptCert.invNormal_law"
  | .infoLeak _ => "AdaptCert.flow_check_necessary"
  | .stage1CutoffDesignDependent _ => "AdaptCert.cutoff_check_necessary"
  | .unknownCohort _ => "AdaptCert.protocol_sound_invNormal"
  | .fisherMultiHypothesis => "AdaptCert.protocol_sound_fisher"
  | .fisherParamsInvalid => "AdaptCert.bauerKoehne_level"
  | .fisherBudgetExceeded => "AdaptCert.bauerKoehne_le"
  | .fisherReallocationUnsupported => "AdaptCert.protocol_sound_fisher"
  | .incrementsDecisionReadsData => "AdaptCert.protocol_sound_invNormal"
  | .incrementsReallocationUnsupported => "AdaptCert.protocol_sound_invNormal"
  | .incrementsFisherUnsupported => "AdaptCert.protocol_sound_fisher"
  | .interimEfficacyStopUnsupported => "AdaptCert.protocol_sound_invNormal_gs"
  | .gsBoundaryMissing => "AdaptCert.protocol_sound_invNormal_gs"
  | .gsBoundaryExceedsAlpha => "AdaptCert.invNormal_gs_le"
  | .nonBonfClosureUnsupported => "AdaptCert.adaptive_simes_closed_fwer_le"
  | .dunnettParamsInvalid => "AdaptCert.adaptive_dunnett_closed_fwer_le"
  | .dunnettBudgetExceeded => "AdaptCert.Dunnett.dunnett_integral_le_upper"
  | .simesDroppedArmsUnsupported => "AdaptCert.adaptive_simes_closed_fwer_le"

/-- The kind of evidence behind a violation: `counterexample` (a Lean theorem exhibits error
    inflation when the condition fails, at protocol level for `info_leak` and the stage-1
    cut-off, in the general kernel model for weights and an over-budget intersection test);
    `condition_unmet` (a sufficient condition of the soundness theorem fails, no inflation is
    proved); `unsupported` (the feature is outside the formalized fragment);
    `invalid_specification` (an ill-formed protocol). -/
def Violation.basis : Violation → String
  | .infoLeak _ | .stage1CutoffDesignDependent _ | .closureBudgetExceeded
  | .dataDependentWeights => "counterexample"
  | .graphNotCertified | .closureIncomplete _ | .fisherBudgetExceeded
  | .incrementsDecisionReadsData | .gsBoundaryExceedsAlpha
  | .dunnettBudgetExceeded => "condition_unmet"
  | .fisherMultiHypothesis | .fisherReallocationUnsupported | .incrementsReallocationUnsupported
  | .incrementsFisherUnsupported | .interimEfficacyStopUnsupported
  | .nonBonfClosureUnsupported | .simesDroppedArmsUnsupported => "unsupported"
  | .alphaOutOfRange | .infoFractionInvalid | .unknownCohort _
  | .fisherParamsInvalid | .gsBoundaryMissing | .dunnettParamsInvalid => "invalid_specification"

/-! ### The checker and its specification -/

/-- Diagnostic only: an intersection (as a list of indices) without a declared test, found by
    scanning the `2^m` bitmask subsets. The verdict is decided by the `Finset`-quantified
    coverage condition, not by this scan. -/
def missingIntersection (tests : List (Finset (Fin m) × (Fin m → ℚ))) : List ℕ :=
  match (allSubsets (m := m)).find?
      (fun J => decide (J.Nonempty ∧ ¬ ∃ e ∈ tests, e.1 = J)) with
  | some J => ((List.finRange m).filter (· ∈ J)).map (·.1)
  | none => []

/-- Violations from the closure specification. -/
def closureViolations : ClosureSpec m → List Violation
  | .graph s => if certifyFast s = true then [] else [.graphNotCertified]
  | .explicit tests =>
    (if ∀ J : Finset (Fin m), J.Nonempty → ∃ e ∈ tests, e.1 = J then []
      else [.closureIncomplete (missingIntersection tests)]) ++
    (if ∀ e ∈ tests, (∀ j ∈ e.1, 0 ≤ e.2 j) ∧ ∑ j ∈ e.1, e.2 j ≤ 1 then []
      else [.closureBudgetExceeded])
  | .coPrimary => []
  | .simes => []
  | .dunnett ρ crits =>
    if 0 < ρ ∧ ρ < 1 ∧ ∀ k : Fin m, ∃ e ∈ crits, e.1 = k.1 + 1 ∧ 0 < e.2 then []
    else [.dunnettParamsInvalid]

/-- Decidable combinators for `Option` predicates (avoids slow typeclass search on raw `match`). -/
def optAll {α : Type*} (o : Option α) (p : α → Prop) : Prop :=
  match o with | none => True | some a => p a

instance {α : Type*} (o : Option α) (p : α → Prop) [∀ a, Decidable (p a)] :
    Decidable (optAll o p) := by
  cases o <;> dsimp [optAll] <;> infer_instance

def optSome {α : Type*} (o : Option α) (p : α → Prop) : Prop :=
  match o with | none => False | some a => p a

instance {α : Type*} (o : Option α) (p : α → Prop) [∀ a, Decidable (p a)] :
    Decidable (optSome o p) := by
  cases o <;> dsimp [optSome] <;> infer_instance

/-- Dunnett critical-value budget check (decidable). -/
def DunnettBudOk (m : ℕ) (ρ α : ℚ) (crits : List (ℕ × ℚ)) : Prop :=
  ∀ k : Fin m,
    optAll ((crits.find? fun e => decide (e.1 = k.1 + 1)).map (·.2))
      (fun d => Dunnett.dunnettUpperBound (k.1 + 1) ρ d ≤ α)

instance (m : ℕ) (ρ α : ℚ) (crits : List (ℕ × ℚ)) : Decidable (DunnettBudOk m ρ α crits) := by
  unfold DunnettBudOk; infer_instance

/-- Extra checks for non-Bonferroni closures (`simes`, `dunnett`): require non-reallocating
    inverse-normal combination without interim efficacy stopping; for Simes, require that no
    declared adaptation drops a hypothesis (the formal `PRDS` premise forces exactly uniform
    true-null p-values, which excludes the p-value `1` of a dropped arm); for Dunnett, require
    that every declared critical value `d_k` satisfies `Dunnett.dunnettUpperBound k ρ d_k ≤ alpha`. -/
def Protocol.NonBonfOk (P : Protocol m) : Prop :=
  match P.closure with
  | .graph _ | .explicit _ | .coPrimary => True
  | .simes =>
    (P.combination.isInvNormal = true ∧ ¬ P.Reallocates ∧ P.interimEfficacyStop = .none) ∧
      ¬ P.DropsArms
  | .dunnett ρ crits =>
    P.combination.isInvNormal = true ∧ ¬ P.Reallocates ∧ P.interimEfficacyStop = .none ∧
      DunnettBudOk m ρ P.alpha crits

instance (P : Protocol m) : Decidable P.NonBonfOk := by
  unfold Protocol.NonBonfOk
  cases P.closure <;> dsimp only <;> infer_instance

def nonBonfViolations (P : Protocol m) : List Violation :=
  match P.closure with
  | .graph _ | .explicit _ | .coPrimary => []
  | .simes =>
    (if P.combination.isInvNormal = true ∧ ¬ P.Reallocates ∧ P.interimEfficacyStop = .none then []
      else [.nonBonfClosureUnsupported]) ++
    (if P.DropsArms then [.simesDroppedArmsUnsupported] else [])
  | .dunnett ρ crits =>
    (if P.combination.isInvNormal = true ∧ ¬ P.Reallocates ∧ P.interimEfficacyStop = .none then []
      else [.nonBonfClosureUnsupported]) ++
    (if DunnettBudOk m ρ P.alpha crits then [] else [.dunnettBudgetExceeded])

/-- Lookup the `(c₁, c₂)` group-sequential boundary for local weight `w`. -/
def lookupGsBoundary (entries : List (ℚ × ℚ × ℚ)) (w : ℚ) : Option (ℚ × ℚ) :=
  (entries.find? fun e => decide (e.1 = w)).map (·.2)

/-- Coverage check for group-sequential boundaries. -/
def GsCovOk (cl : ClosureSpec m) (entries : List (ℚ × ℚ × ℚ)) : Prop :=
  ∀ J : Finset (Fin m), J.Nonempty →
    optAll (cl.weights J) fun w => ∀ j ∈ J, 0 < w j →
      optSome (lookupGsBoundary entries (w j)) fun p => 0 < p.1 ∧ 0 < p.2

instance (cl : ClosureSpec m) (entries : List (ℚ × ℚ × ℚ)) : Decidable (GsCovOk cl entries) := by
  unfold GsCovOk; infer_instance

/-- Budget check for group-sequential boundaries. -/
def GsBudOk (cl : ClosureSpec m) (t α : ℚ) (entries : List (ℚ × ℚ × ℚ)) : Prop :=
  ∀ J : Finset (Fin m), J.Nonempty →
    optAll (cl.weights J) fun w => ∀ j ∈ J, 0 < w j →
      optAll (lookupGsBoundary entries (w j)) fun p =>
        GroupSeq.gsUpperBound t p.1 p.2 ≤ w j * α

instance (cl : ClosureSpec m) (t α : ℚ) (entries : List (ℚ × ℚ × ℚ)) :
    Decidable (GsBudOk cl t α entries) := by
  unfold GsBudOk; infer_instance

/-- Group-sequential interim efficacy stopping condition. -/
def Protocol.GsOk (P : Protocol m) : Prop :=
  match P.interimEfficacyStop with
  | .none => True
  | .unspecified => False
  | .boundaries entries =>
    match P.combination with
    | .inverseNormal (.fixed t) =>
      0 < t ∧ t < 1 ∧ ¬ P.Reallocates ∧ P.stage2Mode = .cohorts ∧ P.closure.isBonfLike = true ∧
      GsCovOk P.closure entries ∧ GsBudOk P.closure t P.alpha entries
    | _ => False

instance (P : Protocol m) : Decidable P.GsOk := by
  unfold Protocol.GsOk
  cases P.interimEfficacyStop with
  | none => dsimp only; infer_instance
  | unspecified => dsimp only; infer_instance
  | boundaries entries =>
    dsimp only
    cases P.combination with
    | inverseNormal ws =>
      cases ws with
      | fixed t => dsimp only; infer_instance
      | interimChoice _ => dsimp only; infer_instance
    | fisher _ _ _ => dsimp only; infer_instance

def gsViolations (P : Protocol m) : List Violation :=
  match P.interimEfficacyStop with
  | .none => []
  | .unspecified => [.interimEfficacyStopUnsupported]
  | .boundaries entries =>
    match P.combination with
    | .inverseNormal (.fixed t) =>
      (if 0 < t ∧ t < 1 ∧ ¬ P.Reallocates ∧ P.stage2Mode = .cohorts ∧ P.closure.isBonfLike = true
        then [] else [.interimEfficacyStopUnsupported]) ++
      (if GsCovOk P.closure entries then [] else [.gsBoundaryMissing]) ++
      (if GsBudOk P.closure t P.alpha entries then [] else [.gsBoundaryExceedsAlpha])
    | _ => [.interimEfficacyStopUnsupported]

/-- Violations from the combination rule. -/
def combViolations (P : Protocol m) : List Violation :=
  match P.combination with
  | .inverseNormal (.fixed t) => if 0 ≤ t ∧ t ≤ 1 then [] else [.infoFractionInvalid]
  | .inverseNormal (.interimChoice _) => [.dataDependentWeights]
  | .fisher a₁ a₀ c =>
    (if m = 1 then [] else [.fisherMultiHypothesis]) ++
    (if 0 < c ∧ c ≤ a₁ ∧ a₁ < a₀ ∧ a₀ ≤ 1 then
      (if a₁ + c * logUpper (a₀ / a₁) ≤ P.alpha * P.closure.mass then []
        else [.fisherBudgetExceeded])
     else [.fisherParamsInvalid]) ++
    (if P.Reallocates then [.fisherReallocationUnsupported] else [])

/-- One violation per hypothesis whose stage-1 analysis cut-off is not pre-fixed. -/
def cutoffViolations (P : Protocol m) : List Violation :=
  ((List.finRange m).filter (fun i => decide (P.stage1Cutoff i ≠ .prefixed))).map
    fun i => .stage1CutoffDesignDependent i.1

/-- Violations of the information-flow declarations. -/
def flowViolations (P : Protocol m) : List Violation :=
  (if ∀ c ∈ P.interimReads ++ P.stage2Uses, c ∈ P.cohorts then []
    else [.unknownCohort (((P.interimReads ++ P.stage2Uses).filter
      (fun c => decide (c ∉ P.cohorts))).eraseDups)]) ++
  match P.stage2Mode with
  | .cohorts =>
    if ∀ c ∈ P.stage2Uses, c ∉ P.interimReads then []
      else [.infoLeak ((P.stage2Uses.filter (fun c => decide (c ∈ P.interimReads))).eraseDups)]
  | .logrankIncrements b =>
    (if b = true then [] else [.incrementsDecisionReadsData]) ++
    (if P.Reallocates then [.incrementsReallocationUnsupported] else []) ++
    (if P.combination.isInvNormal = true then [] else [.incrementsFisherUnsupported])

/-- The checker: the empty list means `CERTIFIED`. -/
def checkProtocol (P : Protocol m) : List Violation :=
  (if 0 < P.alpha ∧ P.alpha < 1 then [] else [.alphaOutOfRange]) ++
  closureViolations P.closure ++ combViolations P ++ cutoffViolations P ++ flowViolations P ++
  nonBonfViolations P ++ gsViolations P

/-- Specification of the checker: the conjunction of the design-level conditions. -/
def Protocol.Sound (P : Protocol m) : Prop :=
  (0 < P.alpha ∧ P.alpha < 1) ∧ P.closure.Ok ∧ P.CombOk ∧
    (∀ i, P.stage1Cutoff i = .prefixed) ∧ P.FlowOk ∧ P.NonBonfOk ∧ P.GsOk

theorem closureViolations_eq_nil_iff (cl : ClosureSpec m) : closureViolations cl = [] ↔ cl.Ok := by
  cases cl with
  | graph s => by_cases h : certifyFast s = true <;> simp [closureViolations, ClosureSpec.Ok, h]
  | explicit tests =>
    by_cases h1 : ∀ J : Finset (Fin m), J.Nonempty → ∃ e ∈ tests, e.1 = J <;>
      by_cases h2 : ∀ e ∈ tests, (∀ j ∈ e.1, 0 ≤ e.2 j) ∧ ∑ j ∈ e.1, e.2 j ≤ 1 <;>
      simp [closureViolations, ClosureSpec.Ok, *]
  | coPrimary => simp [closureViolations, ClosureSpec.Ok]
  | simes => simp [closureViolations, ClosureSpec.Ok]
  | dunnett ρ crits =>
    by_cases h : 0 < ρ ∧ ρ < 1 ∧ ∀ k : Fin m, ∃ e ∈ crits, e.1 = k.1 + 1 ∧ 0 < e.2 <;>
      simp [closureViolations, ClosureSpec.Ok, h]

theorem nonBonfViolations_eq_nil_iff (P : Protocol m) :
    nonBonfViolations P = [] ↔ P.NonBonfOk := by
  unfold nonBonfViolations Protocol.NonBonfOk
  cases P.closure with
  | graph _ | explicit _ | coPrimary => simp
  | simes =>
    by_cases h1 : P.combination.isInvNormal = true ∧ ¬ P.Reallocates ∧ P.interimEfficacyStop = .none <;>
      by_cases h2 : P.DropsArms <;>
      simp [h1, h2]
  | dunnett ρ crits =>
    by_cases h1 : P.combination.isInvNormal = true ∧ ¬ P.Reallocates ∧ P.interimEfficacyStop = .none <;>
      by_cases h2 : DunnettBudOk m ρ P.alpha crits <;>
      simp [h1, h2]

theorem gsViolations_eq_nil_iff (P : Protocol m) : gsViolations P = [] ↔ P.GsOk := by
  unfold gsViolations Protocol.GsOk
  cases P.interimEfficacyStop with
  | none => simp
  | unspecified => simp
  | boundaries entries =>
    dsimp only
    cases P.combination with
    | inverseNormal ws =>
      cases ws with
      | fixed t =>
        dsimp only
        by_cases h1 : 0 < t ∧ t < 1 ∧ ¬ P.Reallocates ∧ P.stage2Mode = .cohorts ∧
            P.closure.isBonfLike = true <;>
          by_cases h2 : GsCovOk P.closure entries <;>
          by_cases h3 : GsBudOk P.closure t P.alpha entries <;>
          simp [h1, h2, h3]
      | interimChoice _ => simp
    | fisher _ _ _ => simp

theorem combViolations_eq_nil_iff (P : Protocol m) : combViolations P = [] ↔ P.CombOk := by
  unfold combViolations Protocol.CombOk
  rcases hc : P.combination with (_ | _) | ⟨a₁, a₀, c⟩
  · rename_i t
    by_cases h : 0 ≤ t ∧ t ≤ 1 <;> simp [Combination.Ok, WeightSpec.Ok, h]
  · simp [Combination.Ok, WeightSpec.Ok]
  · by_cases h1 : m = 1 <;> by_cases h2 : 0 < c ∧ c ≤ a₁ ∧ a₁ < a₀ ∧ a₀ ≤ 1 <;>
      by_cases h3 : a₁ + c * logUpper (a₀ / a₁) ≤ P.alpha * P.closure.mass <;>
      by_cases h4 : P.Reallocates <;>
      simp [Combination.Ok, h1, h2, h3, h4]

theorem cutoffViolations_eq_nil_iff (P : Protocol m) :
    cutoffViolations P = [] ↔ ∀ i, P.stage1Cutoff i = .prefixed := by
  unfold cutoffViolations
  simp [List.filter_eq_nil_iff]

theorem flowViolations_eq_nil_iff (P : Protocol m) : flowViolations P = [] ↔ P.FlowOk := by
  unfold flowViolations Protocol.FlowOk Protocol.FlowSeparated
  by_cases h1 : ∀ c ∈ P.interimReads ++ P.stage2Uses, c ∈ P.cohorts <;>
  cases P.stage2Mode with
  | cohorts => by_cases h2 : ∀ c ∈ P.stage2Uses, c ∉ P.interimReads <;> simp [*]
  | logrankIncrements b =>
    by_cases h2 : P.Reallocates <;> by_cases h3 : P.combination.isInvNormal = true <;>
      cases b <;> simp [*]

/-- An accepted flow with interim reallocation or a Fisher combination is cohort-separated. -/
theorem Protocol.flowSeparated_of_flowOk {P : Protocol m} (h : P.FlowOk)
    (hx : P.Reallocates ∨ P.combination.isInvNormal = false) : P.FlowSeparated := by
  unfold Protocol.FlowOk at h
  cases hs : P.stage2Mode with
  | cohorts => simpa [hs] using h
  | logrankIncrements b =>
    simp only [hs] at h
    rcases hx with hx | hx
    · exact absurd hx h.2.2.1
    · simp [h.2.2.2] at hx

/-- The checker accepts exactly the protocols satisfying the specification `Protocol.Sound`. -/
theorem checkProtocol_eq_nil_iff (P : Protocol m) : checkProtocol P = [] ↔ P.Sound := by
  unfold checkProtocol Protocol.Sound
  simp only [List.append_eq_nil_iff, closureViolations_eq_nil_iff, combViolations_eq_nil_iff,
    cutoffViolations_eq_nil_iff, flowViolations_eq_nil_iff, nonBonfViolations_eq_nil_iff,
    gsViolations_eq_nil_iff]
  by_cases h1 : 0 < P.alpha ∧ P.alpha < 1 <;> simp [h1, and_assoc]

/-! ### The upper-tail p-value of an `N(0,1)` statistic is super-uniform -/

/-- If `X ~ N(0,1)` under a probability measure `μ`, then `p = N(0,1) [X, ∞)` is super-uniform:
    `μ {p ≤ u} ≤ u`. The upper tail `F x = N(0,1) [x, ∞)` is antitone, so `{F ≤ u}` is an
    up-set `⊆ [a, ∞)` for `a` its infimum, and `N(0,1) [a, ∞) = N(0,1) (a, ∞) ≤ u` because the
    Gaussian has no atoms and `F ≤ u` on `(a, ∞)`. -/
theorem tail_superUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (h : μ.map X = gaussianReal 0 1) :
    SuperUniform μ (fun ω => (gaussianReal 0 1 (Ici (X ω))).toReal) := by
  set γ := gaussianReal 0 1 with hγ
  set F : ℝ → ℝ := fun x => (γ (Ici x)).toReal with hF
  have hanti : Antitone F := fun x y hxy =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.2 hxy))
  have hFm : Measurable F := hanti.measurable
  have hFnn : ∀ x, 0 ≤ F x := fun x => ENNReal.toReal_nonneg
  have hle : ∀ x u, 0 ≤ u → F x ≤ u → γ (Ici x) ≤ ENNReal.ofReal u := fun x u hu hx =>
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hu).2 hx
  intro u
  have hS : MeasurableSet {x | F x ≤ u} := hFm measurableSet_Iic
  have hmu : μ {ω | F (X ω) ≤ u} = γ {x | F x ≤ u} := by
    rw [← h, Measure.map_apply hX hS]; rfl
  show μ {ω | F (X ω) ≤ u} ≤ ENNReal.ofReal u
  rw [hmu]
  by_cases hu0 : u < 0
  · have : {x | F x ≤ u} = ∅ := by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hu0 (hFnn x)
    rw [this, measure_empty]; exact zero_le
  push Not at hu0
  by_cases hu1 : 1 ≤ u
  · exact (prob_le_one).trans (ENNReal.one_le_ofReal.2 hu1)
  push Not at hu1
  by_cases hne : ({x | F x ≤ u} : Set ℝ).Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]; exact zero_le
  have hbdd : BddBelow {x | F x ≤ u} := by
    by_contra hnb
    rw [not_bddBelow_iff] at hnb
    have hall : ∀ n : ℕ, γ (Ici (-(n : ℝ))) ≤ ENNReal.ofReal u := by
      intro n
      obtain ⟨x, hx, hxn⟩ := hnb (-(n : ℝ))
      exact hle _ u hu0 ((hanti hxn.le).trans hx)
    have hmono : Monotone (fun n : ℕ => Ici (-(n : ℝ))) := fun n n' hnn =>
      Ici_subset_Ici.2 (by simpa using (Nat.cast_le (α := ℝ)).2 hnn)
    have ht := tendsto_measure_iUnion_atTop (μ := γ) hmono
    have hU : (⋃ n : ℕ, Ici (-(n : ℝ))) = univ := by
      ext x; simp only [mem_iUnion, mem_Ici, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_ge (-x)
      exact ⟨n, by linarith⟩
    rw [hU, measure_univ] at ht
    have := le_of_tendsto' ht hall
    exact absurd (ENNReal.one_le_ofReal.1 this) (not_le.2 hu1)
  set a := sInf {x | F x ≤ u} with ha
  have hsub : {x | F x ≤ u} ⊆ Ici a := fun x hx => csInf_le hbdd hx
  have hgt : ∀ y, a < y → γ (Ici y) ≤ ENNReal.ofReal u := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt hne hy
    exact hle _ u hu0 ((hanti hxy.le).trans hx)
  have hmono : Monotone (fun n : ℕ => Ici (a + 1 / ((n : ℝ) + 1))) := by
    intro n n' hnn
    refine Ici_subset_Ici.2 ?_
    have : (n : ℝ) + 1 ≤ n' + 1 := by simpa using (Nat.cast_le (α := ℝ)).2 hnn
    have := one_div_le_one_div_of_le (by positivity) this
    linarith
  have hU : (⋃ n : ℕ, Ici (a + 1 / ((n : ℝ) + 1))) = Ioi a := by
    ext x; simp only [mem_iUnion, mem_Ici, mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
      exact ⟨n, by linarith⟩
  have ht := tendsto_measure_iUnion_atTop (μ := γ) hmono
  rw [hU] at ht
  have h1 : γ (Ioi a) ≤ ENNReal.ofReal u :=
    le_of_tendsto' ht fun n => hgt _ (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  have hat : γ {a} = 0 := by
    have : NullSingletonClass γ := nullSingletonClass_gaussianReal (by norm_num)
    exact measure_singleton a
  calc γ {x | F x ≤ u} ≤ γ (Ici a) := measure_mono hsub
    _ = γ (Ioi a) := (measure_congr (Ioi_ae_eq_Ici' hat)).symm
    _ ≤ ENNReal.ofReal u := h1

/-- Overwriting a super-uniform p-value by `1` on an event keeps it super-uniform: a dropped arm
    can only lose rejections. -/
theorem superUniform_ite_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : SuperUniform μ X) (keep : Ω → Prop)
    [DecidablePred keep] : SuperUniform μ (fun ω => if keep ω then X ω else 1) := by
  intro u
  by_cases hu : u < 1
  · refine le_trans (measure_mono fun ω hω => ?_) (hX u)
    by_cases hk : keep ω
    · simpa [hk] using hω
    · simp [hk] at hω; linarith
  · exact prob_le_one.trans (ENNReal.one_le_ofReal.2 (not_lt.1 hu))

/-! ### Information flow: marginal validity implies conditional validity -/

section Flow

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- If `G ω₁ ω₂` does not depend on `ω₁`, the law of `G` under the product `μ₁ ⊗ ν₂` (a
    *marginal* law) is the conditional law `ν₂.map (G ω₁)` for every `ω₁`. -/
theorem flow_map_eq {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {ν₂ : Measure Ω₂} [SFinite ν₂]
    {G : Ω₁ → Ω₂ → ℝ} (hG : Measurable fun ω : Ω₁ × Ω₂ => G ω.1 ω.2)
    (hflow : ∀ ω₁ ω₁' ω₂, G ω₁ ω₂ = G ω₁' ω₂) (ω₁ : Ω₁) :
    (μ₁.prod ν₂).map (fun ω : Ω₁ × Ω₂ => G ω.1 ω.2) = ν₂.map (G ω₁) := by
  have hGm : Measurable (G ω₁) := hG.comp measurable_prodMk_left
  have : (fun ω : Ω₁ × Ω₂ => G ω.1 ω.2) = G ω₁ ∘ Prod.snd := by
    funext ω; exact hflow _ _ _
  rw [this, ← Measure.map_map hGm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]

/-- Same for super-uniformity: marginal validity under `μ₁ ⊗ ν₂` of a statistic that does not
    read `ω₁` is conditional validity under `ν₂`. -/
theorem flow_superUniform {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {ν₂ : Measure Ω₂}
    [SFinite ν₂] {G : Ω₁ → Ω₂ → ℝ} (hflow : ∀ ω₁ ω₁' ω₂, G ω₁ ω₂ = G ω₁' ω₂)
    (h : SuperUniform (μ₁.prod ν₂) (fun ω : Ω₁ × Ω₂ => G ω.1 ω.2)) (ω₁ : Ω₁) :
    SuperUniform ν₂ (G ω₁) := by
  intro u
  have hset : {ω : Ω₁ × Ω₂ | G ω.1 ω.2 ≤ u} = univ ×ˢ {ω₂ | G ω₁ ω₂ ≤ u} := by
    ext ω
    simp only [mem_ofPred_eq, mem_prod, mem_univ, true_and]
    rw [hflow ω.1 ω₁ ω.2]
  have := h u
  rw [hset, Measure.prod_prod, measure_univ, one_mul] at this
  exact this

end Flow

/-! ### Semantics of the protocol: weights, local tests -/

section Semantics

variable {m : ℕ}

/-- The inverse-normal weight specification of a protocol (a placeholder `fixed 1` for
    non-inverse-normal protocols, whose realizations do not use it). -/
def Combination.weightSpec : Combination → WeightSpec
  | .inverseNormal w => w
  | .fisher .. => .fixed 1

def Protocol.weightSpec (P : Protocol m) : WeightSpec := P.combination.weightSpec

/-- Real-valued weight function of the protocol's closure: the weights of `H_J` (`0` if `H_J`
    has no declared test; that case is handled by `Protocol.localTest`, not by the weights). -/
noncomputable def Protocol.wReal (P : Protocol m) (J : Finset (Fin m)) (j : Fin m) : ℝ :=
  match P.closure.weights J with
  | some w => (w j : ℝ)
  | none => 0

/-- The pre-planned local test of `H_J` on p-values `q`: weighted Bonferroni at level `alpha`
    with the closure weights of `H_J`; an intersection **without a declared test is rejected
    outright** (no test, no protection), which is what an incomplete closure means. For a
    co-primary claim the local test is `{q j ≤ alpha for all j}`, so the closed test rejects
    all hypotheses or none. -/
noncomputable def Protocol.localTest (P : Protocol m) {Ω : Type*} (q : Ω → Fin m → ℝ)
    (J : Finset (Fin m)) : Set Ω :=
  if P.closure.isCoPrimary then {ω | ∀ j, q ω j ≤ (P.alpha : ℝ)}
  else if (P.closure.weights J).isSome then bonfLocal (P.alpha : ℝ) P.wReal q J else Set.univ

/-- The pre-planned local test of a nonempty intersection of an accepted closure lies in the
    weighted-Bonferroni test with the closure weights (equal to it, except for a co-primary
    claim, where it is the smaller intersection–union region). -/
theorem Protocol.localTest_subset_bonf (P : Protocol m) {Ω : Type*} (q : Ω → Fin m → ℝ)
    {J : Finset (Fin m)} (hJ : J.Nonempty) {w : Fin m → ℚ} (hw : P.closure.weights J = some w) :
    P.localTest q J ⊆ bonfLocal (P.alpha : ℝ) P.wReal q J := by
  intro ω hω
  by_cases hcp : P.closure.isCoPrimary = true
  · have hc : P.closure = .coPrimary := by
      cases h : P.closure <;> simp_all [ClosureSpec.isCoPrimary]
    simp only [Protocol.localTest, hcp, if_true, Set.mem_setOf_eq] at hω
    refine ⟨J.min' hJ, J.min'_mem hJ, ?_⟩
    have h1 : P.wReal J (J.min' hJ) = 1 := by
      simp [Protocol.wReal, hc, ClosureSpec.weights, coPrimaryW, Finset.coe_min' hJ]
    rw [h1, mul_one]
    exact hω _
  · simpa [Protocol.localTest, hcp, hw] using hω

end Semantics

/-! ### Independent increments with a statistic-only interim decision -/

section Increments

variable {Ω₁ Ω₂ D E : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]
  [MeasurableSpace E]

/-- **A decision through the interim statistic preserves independent increments.** Suppose that
    for every *fixed* design `δ` the stage-2 increment `Y δ` is independent of the interim
    statistic `S` with law `γ` (the independent-increments property of the log-rank process),
    and that the interim decision is `g ∘ S`, a function of the interim statistic only. Then in
    the adaptive trial the pair `(S, Y (g S))` still has the product law `law(S) ⊗ γ`. The design
    space is countable (integer event or sample sizes, finitely many arm choices), so the trial
    splits into the events `{g S = δ}`, on each of which the realized design is fixed. -/
theorem incr_joint_law [Countable D] [MeasurableSingletonClass D]
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {ν : Kernel D Ω₂} [IsMarkovKernel ν]
    {S : Ω₁ → E} (hS : Measurable S) {g : E → D} (hg : Measurable g)
    {Y : D → Ω₁ × Ω₂ → ℝ} (hY : Measurable (fun p : D × (Ω₁ × Ω₂) => Y p.1 p.2))
    {γ : Measure ℝ} [IsProbabilityMeasure γ]
    (hind : ∀ δ, (μ₁.prod (ν δ)).map (fun ω => (S ω.1, Y δ ω)) = (μ₁.map S).prod γ) :
    (μ₁ ⊗ₘ ν.comap (g ∘ S) (hg.comp hS)).map (fun ω => (S ω.1, Y (g (S ω.1)) ω)) =
      (μ₁.map S).prod γ := by
  have hG : ∀ δ, Measurable (fun ω : Ω₁ × Ω₂ => (S ω.1, Y δ ω)) := fun δ =>
    (hS.comp measurable_fst).prodMk (hY.comp (measurable_const.prodMk measurable_id))
  have hF : Measurable (fun ω : Ω₁ × Ω₂ => (S ω.1, Y (g (S ω.1)) ω)) :=
    (hS.comp measurable_fst).prodMk
      (hY.comp (((hg.comp hS).comp measurable_fst).prodMk measurable_id))
  have hDset : ∀ δ : D, MeasurableSet {p : E × ℝ | g p.1 = δ} :=
    fun δ => (hg.comp measurable_fst) (measurableSet_singleton δ)
  ext A hA
  have hT : ∀ δ : D,
      MeasurableSet ((fun ω : Ω₁ × Ω₂ => (S ω.1, Y δ ω)) ⁻¹' (A ∩ {p | g p.1 = δ})) :=
    fun δ => hG δ (hA.inter (hDset δ))
  have hsplit : (fun ω : Ω₁ × Ω₂ => (S ω.1, Y (g (S ω.1)) ω)) ⁻¹' A =
      ⋃ δ, (fun ω : Ω₁ × Ω₂ => (S ω.1, Y δ ω)) ⁻¹' (A ∩ {p | g p.1 = δ}) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_setOf_eq]
    constructor
    · intro h; exact ⟨g (S ω.1), h, rfl⟩
    · rintro ⟨δ, h, hδ⟩; subst hδ; exact h
  have hsplitA : A = ⋃ δ : D, (A ∩ {p : E × ℝ | g p.1 = δ}) := by
    ext p; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun δ : D =>
      (fun ω : Ω₁ × Ω₂ => (S ω.1, Y δ ω)) ⁻¹' (A ∩ {p | g p.1 = δ})) := by
    intro δ δ' hne
    exact Set.disjoint_left.2 fun ω h h' => hne (h.2.symm.trans h'.2)
  have hdisjA : Pairwise (Function.onFun Disjoint fun δ : D => A ∩ {p : E × ℝ | g p.1 = δ}) := by
    intro δ δ' hne
    exact Set.disjoint_left.2 fun p h h' => hne (h.2.symm.trans h'.2)
  rw [Measure.map_apply hF hA, hsplit, measure_iUnion hdisj hT]
  conv_rhs => rw [hsplitA, measure_iUnion hdisjA (fun δ => hA.inter (hDset δ))]
  congr 1
  funext δ
  rw [← hind δ, Measure.map_apply (hG δ) (hA.inter (hDset δ)), Measure.compProd_apply (hT δ),
    Measure.prod_apply (hT δ)]
  refine lintegral_congr fun ω₁ => ?_
  by_cases hω : g (S ω₁) = δ
  · rw [Kernel.comap_apply]; simp only [Function.comp_apply, hω]
  · have : Prod.mk ω₁ ⁻¹' ((fun ω : Ω₁ × Ω₂ => (S ω.1, Y δ ω)) ⁻¹' (A ∩ {p | g p.1 = δ})) = ∅ := by
      ext ω₂; simp [hω]
    rw [this, measure_empty, measure_empty]

end Increments

/-! ### Realizations of an inverse-normal protocol -/

section InvNormal

variable {m : ℕ} {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]

/-- The protocol-independent part of a realization of a two-stage inverse-normal trial; see
    `InvNormalRealization` for the fields that depend on the protocol. All data below are
    arbitrary subject to the stated measurability and null laws.

    * `μ₁` on `Ω₁`: law of the stage-1 data, the data of the cohorts read at the interim;
      `d : Ω₁ → D`: the interim rule, **any** measurable function of the stage-1 data into the
      design space `D` (re-estimated sample size, arm continuation, enrichment, ...);
    * `ν : Kernel D Ω₂`: the law of the stage-2 data, the data of the cohorts **not** read at
      the interim, given the design. It cannot depend on stage-1 data except through the design;
      this typing is the assumption `cohort_independence`: those patients are new or
      independent of stage 1;
    * `δ₀`: the pre-planned design (used only when the protocol reallocates at the interim);
    * `choice`: the index into `opts` that the interim picks from stage-1 data (only meaningful
      for the invalid `interimChoice` weights);
    * `Z₁ δ`, `Z₂ δ`: the per-hypothesis stage-1 and stage-2 z-statistics when the design is
      `δ`; the stage-1 statistic that is analysed is `Z₁ (d ω₁) ω₁`;
    * `keep δ i = false`: hypothesis `i` is dropped under design `δ`; its p-value is set to `1`
      so that it is not rejected;
    * `I0`: the set of true null hypotheses. The **only** statistical assumptions are `null₁`
      (for every *fixed* design, the stage-1 statistic is `N(0,1)`) and `null₂` (for every
      design, the stage-2 statistic is marginally `N(0,1)` under `μ₁ ⊗ ν δ`). The dependence
      across hypotheses is unrestricted. -/
structure InvNormalData (m : ℕ) (Ω₁ Ω₂ D : Type*) [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace D] where
  μ₁ : Measure Ω₁
  d : Ω₁ → D
  δ₀ : D
  ν : Kernel D Ω₂
  choice : Ω₁ → ℕ
  Z₁ : D → Ω₁ → Fin m → ℝ
  Z₂ : D → Ω₁ → Ω₂ → Fin m → ℝ
  keep : D → Fin m → Bool
  I0 : Finset (Fin m)
  isProb : IsProbabilityMeasure μ₁
  isMarkov : IsMarkovKernel ν
  d_meas : Measurable d
  choice_meas : Measurable choice
  Z₁_meas : ∀ i, Measurable (fun p : D × Ω₁ => Z₁ p.1 p.2 i)
  Z₂_meas : ∀ i, Measurable (fun p : D × Ω₁ × Ω₂ => Z₂ p.1 p.2.1 p.2.2 i)
  keep_meas : ∀ i, Measurable (fun δ => keep δ i)
  null₁ : ∀ i ∈ I0, ∀ δ, μ₁.map (fun ω₁ => Z₁ δ ω₁ i) = gaussianReal 0 1
  null₂ : ∀ i ∈ I0, ∀ δ,
    (μ₁.prod (ν δ)).map (fun ω : Ω₁ × Ω₂ => Z₂ δ ω.1 ω.2 i) = gaussianReal 0 1

namespace InvNormalData

variable (X : InvNormalData m Ω₁ Ω₂ D)

/-- The information fraction `t` used on stage-1 outcome `ω₁`: constant for `fixed t`, picked
    from `opts` by the interim (`choice ω₁`) for `interimChoice opts`. -/
noncomputable def tOf (ws : WeightSpec) (ω₁ : Ω₁) : ℝ :=
  match ws with
  | .fixed t => (t : ℝ)
  | .interimChoice opts => ((opts.getD (X.choice ω₁) 0 : ℚ) : ℝ)

/-- The combined statistic `√t Z₁ + √(1 − t) Z₂` of hypothesis `i` when the interim design is
    `e ω₁`. -/
noncomputable def stat (ws : WeightSpec) (e : Ω₁ → D) (ω : Ω₁ × Ω₂) (i : Fin m) : ℝ :=
  Real.sqrt (X.tOf ws ω.1) * X.Z₁ (e ω.1) ω.1 i +
    Real.sqrt (1 - X.tOf ws ω.1) * X.Z₂ (e ω.1) ω.1 ω.2 i

/-- The combined (upper-tail) p-value `N(0,1) [stat, ∞)`, or `1` if the hypothesis is dropped
    by the design. -/
noncomputable def pvalueWith (ws : WeightSpec) (e : Ω₁ → D) (ω : Ω₁ × Ω₂) (i : Fin m) : ℝ :=
  if X.keep (e ω.1) i = true then (gaussianReal 0 1 (Ici (X.stat ws e ω i))).toReal else 1

theorem measurable_tOf (ws : WeightSpec) : Measurable (X.tOf ws) := by
  cases ws with
  | fixed t => exact measurable_const
  | interimChoice opts =>
    exact (measurable_from_nat (f := fun n : ℕ => ((opts.getD n 0 : ℚ) : ℝ))).comp X.choice_meas

theorem measurable_stat (ws : WeightSpec) {e : Ω₁ → D} (he : Measurable e) (i : Fin m) :
    Measurable (fun ω => X.stat ws e ω i) := by
  have ht : Measurable (fun ω : Ω₁ × Ω₂ => X.tOf ws ω.1) := (X.measurable_tOf ws).comp measurable_fst
  have h1 : Measurable (fun ω : Ω₁ × Ω₂ => X.Z₁ (e ω.1) ω.1 i) :=
    (X.Z₁_meas i).comp ((he.comp measurable_fst).prodMk measurable_fst)
  have h2 : Measurable (fun ω : Ω₁ × Ω₂ => X.Z₂ (e ω.1) ω.1 ω.2 i) :=
    (X.Z₂_meas i).comp ((he.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd))
  exact ((Real.continuous_sqrt.measurable.comp ht).mul h1).add
    ((Real.continuous_sqrt.measurable.comp (measurable_const.sub ht)).mul h2)

theorem measurable_pvalueWith (ws : WeightSpec) {e : Ω₁ → D} (he : Measurable e) (i : Fin m) :
    Measurable (fun ω => X.pvalueWith ws e ω i) := by
  have hanti : Antitone (fun x : ℝ => (gaussianReal 0 1 (Ici x)).toReal) := fun x y hxy =>
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Ici_subset_Ici.2 hxy))
  have hF : Measurable (fun x : ℝ => (gaussianReal 0 1 (Ici x)).toReal) := hanti.measurable
  have hk : MeasurableSet {ω : Ω₁ × Ω₂ | X.keep (e ω.1) i = true} :=
    ((X.keep_meas i).comp (he.comp measurable_fst)) (measurableSet_singleton true)
  exact Measurable.ite hk (hF.comp (X.measurable_stat ws he i)) measurable_const

/-- **The p-value of a true null is super-uniform under any design rule**, for a prespecified
    information fraction `t ∈ [0,1]`, a pre-fixed stage-1 cut-off (`hcut`: the stage-1
    statistic does not depend on the design) and stage-2 statistics that do not read stage-1
    data (`hflow`). The stage-1 law is `null₁` at the pre-planned design, the stage-2
    conditional law is derived from the marginal `null₂` by `flow_map_eq`, and `invNormal_law`
    gives `N(0,1)` for the combination. -/
theorem pvalueWith_superUniform {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {i : Fin m} (hi : i ∈ X.I0)
    (hcut : ∀ δ δ' ω₁, X.Z₁ δ ω₁ i = X.Z₁ δ' ω₁ i)
    (hflow : ∀ δ ω₁ ω₁' ω₂, X.Z₂ δ ω₁ ω₂ i = X.Z₂ δ ω₁' ω₂ i) {e : Ω₁ → D}
    (he : Measurable e) :
    SuperUniform (X.μ₁ ⊗ₘ X.ν.comap e he) (fun ω => X.pvalueWith (.fixed t) e ω i) := by
  haveI := X.isProb
  haveI := X.isMarkov
  have hZ₁m : Measurable (fun ω₁ => X.Z₁ X.δ₀ ω₁ i) :=
    (X.Z₁_meas i).comp (measurable_const.prodMk measurable_id)
  have hZ₂m : Measurable (fun ω : Ω₁ × Ω₂ => X.Z₂ (e ω.1) ω.1 ω.2 i) :=
    (X.Z₂_meas i).comp ((he.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd))
  have hcond : ∀ ω₁, ((X.ν.comap e he) ω₁).map (fun ω₂ => X.Z₂ (e ω₁) ω₁ ω₂ i) =
      gaussianReal 0 1 := by
    intro ω₁
    rw [Kernel.comap_apply]
    have hGm : Measurable (fun ω : Ω₁ × Ω₂ => X.Z₂ (e ω₁) ω.1 ω.2 i) :=
      (X.Z₂_meas i).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    rw [← flow_map_eq (μ₁ := X.μ₁) hGm (hflow (e ω₁)) ω₁]
    exact X.null₂ i hi _
  have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have ht1' : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have hw : Real.sqrt (t : ℝ) ^ 2 + Real.sqrt (1 - (t : ℝ)) ^ 2 = 1 := by
    rw [Real.sq_sqrt ht0', Real.sq_sqrt (by linarith)]; ring
  have hlaw0 := invNormal_law (μ₁ := X.μ₁) (κ := X.ν.comap e he)
    (Z₁ := fun ω₁ => X.Z₁ X.δ₀ ω₁ i) hZ₁m (X.null₁ i hi X.δ₀)
    (Z₂ := fun ω₁ ω₂ => X.Z₂ (e ω₁) ω₁ ω₂ i) hZ₂m hcond hw
  have hfun : (fun ω : Ω₁ × Ω₂ => X.stat (.fixed t) e ω i) =
      fun ω => Real.sqrt (t : ℝ) * X.Z₁ X.δ₀ ω.1 i +
        Real.sqrt (1 - (t : ℝ)) * X.Z₂ (e ω.1) ω.1 ω.2 i := by
    funext ω
    simp only [stat, tOf]
    rw [hcut (e ω.1) X.δ₀ ω.1]
  have hlaw : (X.μ₁ ⊗ₘ X.ν.comap e he).map (fun ω => X.stat (.fixed t) e ω i) =
      gaussianReal 0 1 := by
    rw [hfun]; exact hlaw0
  exact superUniform_ite_one (keep := fun ω : Ω₁ × Ω₂ => X.keep (e ω.1) i = true)
    (tail_superUniform (X.measurable_stat _ he i) hlaw)

/-- **Log-rank increments.** The p-value of a true null is super-uniform when the stage-2
    statistic may read the stage-1 data (it is the increment over all patients), provided that
    for every fixed design it is `N(0,1)` and independent of the vector of interim statistics
    (`hind`, independent increments), and that the interim decision is a measurable function
    `g` of the interim statistics only (`hd`). The design space is countable. -/
theorem pvalueWith_superUniform_incr [Countable D] [MeasurableSingletonClass D]
    {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {i : Fin m} (hi : i ∈ X.I0)
    (hcut : ∀ δ δ' ω₁, X.Z₁ δ ω₁ i = X.Z₁ δ' ω₁ i)
    {g : (Fin m → ℝ) → D} (hg : Measurable g) (hd : ∀ ω₁, X.d ω₁ = g (fun j => X.Z₁ X.δ₀ ω₁ j))
    (hind : ∀ δ, (X.μ₁.prod (X.ν δ)).map
        (fun ω : Ω₁ × Ω₂ => ((fun j => X.Z₁ X.δ₀ ω.1 j), X.Z₂ δ ω.1 ω.2 i)) =
      (X.μ₁.map (fun ω₁ j => X.Z₁ X.δ₀ ω₁ j)).prod (gaussianReal 0 1)) :
    SuperUniform (X.μ₁ ⊗ₘ X.ν.comap X.d X.d_meas) (fun ω => X.pvalueWith (.fixed t) X.d ω i) := by
  have := X.isProb
  have := X.isMarkov
  set S : Ω₁ → Fin m → ℝ := fun ω₁ j => X.Z₁ X.δ₀ ω₁ j with hSdef
  have hS : Measurable S := measurable_pi_iff.mpr fun j =>
    (X.Z₁_meas j).comp ((measurable_const (a := X.δ₀)).prodMk measurable_id)
  have hκ : X.ν.comap X.d X.d_meas = X.ν.comap (g ∘ S) (hg.comp hS) :=
    Kernel.ext fun ω₁ => by rw [Kernel.comap_apply, Kernel.comap_apply, hd]; rfl
  have hjoint := incr_joint_law (μ₁ := X.μ₁) (ν := X.ν) hS hg
    (Y := fun δ ω => X.Z₂ δ ω.1 ω.2 i) (X.Z₂_meas i) hind
  have ht0' : (0 : ℝ) ≤ t := by exact_mod_cast ht0
  have ht1' : (t : ℝ) ≤ 1 := by exact_mod_cast ht1
  have hw : Real.sqrt (t : ℝ) ^ 2 + Real.sqrt (1 - (t : ℝ)) ^ 2 = 1 := by
    rw [Real.sq_sqrt ht0', Real.sq_sqrt (by linarith)]; ring
  set φ : (Fin m → ℝ) × ℝ → ℝ := fun p => Real.sqrt (t : ℝ) * p.1 i + Real.sqrt (1 - (t : ℝ)) * p.2
    with hφdef
  have hφ : Measurable φ :=
    (measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add
      (measurable_const.mul measurable_snd)
  have hF : Measurable (fun ω : Ω₁ × Ω₂ => (S ω.1, X.Z₂ (g (S ω.1)) ω.1 ω.2 i)) :=
    (hS.comp measurable_fst).prodMk ((X.Z₂_meas i).comp
      (((hg.comp hS).comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd)))
  have hstat : (fun ω => X.stat (.fixed t) X.d ω i) =
      φ ∘ (fun ω : Ω₁ × Ω₂ => (S ω.1, X.Z₂ (g (S ω.1)) ω.1 ω.2 i)) := by
    funext ω
    simp only [stat, tOf, Function.comp_apply, hφdef, hSdef]
    rw [hd ω.1, hcut _ X.δ₀ ω.1]
  have hprod : ((X.μ₁.map S).prod (gaussianReal 0 1)).map φ = gaussianReal 0 1 := by
    have h1 : (X.μ₁.map S).map (fun s : Fin m → ℝ => s i) = gaussianReal 0 1 := by
      rw [Measure.map_map (measurable_pi_apply i) hS]; exact X.null₁ i hi X.δ₀
    have h := invNormal_law (μ₁ := X.μ₁.map S)
      (κ := Kernel.const (Fin m → ℝ) (gaussianReal 0 1)) (Z₁ := fun s : Fin m → ℝ => s i)
      (measurable_pi_apply i) h1 (Z₂ := fun (_ : Fin m → ℝ) (y : ℝ) => y) measurable_snd
      (fun _ => by simp [Kernel.const_apply]) hw
    rw [Measure.compProd_const] at h
    exact h
  have hlaw : (X.μ₁ ⊗ₘ X.ν.comap X.d X.d_meas).map (fun ω => X.stat (.fixed t) X.d ω i) =
      gaussianReal 0 1 := by
    rw [hκ, hstat, ← Measure.map_map hφ hF, hjoint, hprod]
  exact superUniform_ite_one (keep := fun ω : Ω₁ × Ω₂ => X.keep (X.d ω.1) i = true)
    (tail_superUniform (X.measurable_stat _ X.d_meas i) hlaw)

end InvNormalData

/-- A realization of the inverse-normal protocol `P`: the data-generating mechanism and trial
    conduct the protocol admits. **Every check the checker performs changes which realizations
    are admitted:**

    * the information-flow check (`P.FlowSeparated`) is the hypothesis of `flow`: if the
      declared cohorts are separated, the stage-2 statistics do not read stage-1 data; if not,
      `flow` is vacuous and `Z₂` may read it (pipeline patients). `null₂` is only a *marginal*
      validity requirement, which a reused-patient statistic can satisfy without being
      conditionally valid;
    * the cut-off check (`stage1Cutoff i = prefixed`) is the hypothesis of `cutoff`: a
      pre-fixed cut-off makes `Z₁ δ ω₁ i` independent of the design `δ`; otherwise the realized
      stage-1 statistic `Z₁ (d ω₁) ω₁ i` may depend on the interim decision, and `null₁` only
      constrains it for each *fixed* design;
    * the weight check (`weightSpec`): `fixed t` gives the constant fraction `t`, while
      `interimChoice opts` makes `t` the function `opts.getD (choice ω₁) 0` of stage-1 data;
    * the closure (`P.closure`) enters through the pre-planned local tests `P.localTest`: an
      intersection without a declared test is rejected outright, and its weights are those
      declared;
    * `reallocate` (`P.Reallocates`): then the local tests are the interim-decided `adapted`
      tests, constrained only by `cep`, the conditional error principle against the
      pre-planned weighted-Bonferroni test `P.wReal` run on the pre-planned design `δ₀`;
    * the stage-2 mode: with log-rank increments (`P.Increments`) the stage-2 statistic may
      read stage-1 data (`Ω₁` then holds the complete follow-up of the patients the interim
      read), and `increments` states the independent-increments law: for every fixed design,
      the stage-2 statistic is `N(0,1)` and independent of the vector of interim statistics
      (the design space is countable). `decision` holds only if the protocol declares that the
      interim decision uses the interim statistics alone; otherwise `d` stays arbitrary.

    The adaptation kinds `sampleSize`, `dropArms` and `enrich` need no field: they are covered
    by the arbitrary rule `d`, design space `D`, kernel `ν` and `keep`, so they cannot be
    audited and are not checked. -/
structure InvNormalRealization (P : Protocol m) (Ω₁ Ω₂ D : Type*) [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace D] extends InvNormalData m Ω₁ Ω₂ D where
  cutoff : ∀ i, P.stage1Cutoff i = .prefixed → ∀ δ δ' ω₁, Z₁ δ ω₁ i = Z₁ δ' ω₁ i
  flow : P.FlowSeparated → ∀ δ ω₁ ω₁' ω₂ i, Z₂ δ ω₁ ω₂ i = Z₂ δ ω₁' ω₂ i
  adapted : Finset (Fin m) → Set (Ω₁ × Ω₂)
  adapted_meas : MeasurableSet (adapted I0)
  cep : P.Reallocates → ∀ᵐ ω₁ ∂μ₁,
    (ν.comap d d_meas) ω₁ (Prod.mk ω₁ ⁻¹' adapted I0) ≤
      preCondError (P.alpha : ℝ) P.wReal (ν.comap (fun _ => δ₀) measurable_const)
        (toInvNormalData.pvalueWith P.weightSpec (fun _ => δ₀)) I0 ω₁
  increments : P.Increments → Countable D ∧ MeasurableSingletonClass D ∧
    ∀ i ∈ I0, ∀ δ, (μ₁.prod (ν δ)).map
        (fun ω : Ω₁ × Ω₂ => ((fun j => Z₁ δ₀ ω.1 j), Z₂ δ ω.1 ω.2 i)) =
      (μ₁.map (fun ω₁ j => Z₁ δ₀ ω₁ j)).prod (gaussianReal 0 1)
  decision : P.stage2Mode = .logrankIncrements true →
    ∃ g : (Fin m → ℝ) → D, Measurable g ∧ ∀ ω₁, d ω₁ = g (fun j => Z₁ δ₀ ω₁ j)

namespace InvNormalRealization

variable {P : Protocol m} (R : InvNormalRealization P Ω₁ Ω₂ D)

/-- The realized stage-2 kernel `ω₁ ↦ ν (d ω₁)`. -/
noncomputable abbrev kernel : Kernel Ω₁ Ω₂ := R.ν.comap R.d R.d_meas

/-- The realized law of the whole trial. -/
noncomputable abbrev law : Measure (Ω₁ × Ω₂) := R.μ₁ ⊗ₘ R.kernel

/-- The realized combined p-values. -/
noncomputable abbrev pvalue : Ω₁ × Ω₂ → Fin m → ℝ :=
  fun ω i => R.toInvNormalData.pvalueWith P.weightSpec R.d ω i

/-- The local tests of the procedure: the interim-decided `adapted` tests if the protocol
    reallocates, otherwise the pre-planned weighted-Bonferroni tests of the closure. -/
noncomputable def localTests : Finset (Fin m) → Set (Ω₁ × Ω₂) :=
  if P.Reallocates then R.adapted else P.localTest R.pvalue

/-- If the realized trial has no true nulls, any closed test trivially rejects one with
    probability `0`. -/
theorem law_closedRejectsSome_of_eq_empty (L : Finset (Fin m) → Set (Ω₁ × Ω₂))
    (hI : R.I0 = ∅) (x : ℝ≥0∞) : R.law (ClosedRejectsSome L R.I0) ≤ x := by
  have : ClosedRejectsSome L R.I0 = ∅ := by ext ω; simp [ClosedRejectsSome, hI]
  rw [this, measure_empty]; exact zero_le

/-- Cohort-separated stage 2 (`FlowSeparated`) and a fixed information fraction make the combined
    p-value of every true null super-uniform, under any interim design rule `e`. -/
theorem superUniform_of_flowSeparated {t : ℚ} (hwt : P.weightSpec = .fixed t) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hcut : ∀ i, P.stage1Cutoff i = .prefixed) (hsep : P.FlowSeparated)
    (e : Ω₁ → D) (he : Measurable e) :
    ∀ i ∈ R.I0, SuperUniform (R.μ₁ ⊗ₘ R.ν.comap e he)
      (fun ω => R.toInvNormalData.pvalueWith P.weightSpec e ω i) := by
  intro i hi
  rw [hwt]
  exact R.toInvNormalData.pvalueWith_superUniform ht0 ht1 hi (R.cutoff i (hcut i))
    (fun δ ω₁ ω₁' ω₂ => R.flow hsep δ ω₁ ω₁' ω₂ i) he

/-- The accepted information flow (`FlowOk`: disjoint cohorts, or log-rank increments with a
    statistic-only decision) and a fixed information fraction make the combined p-value of every
    true null super-uniform under the realized law. -/
theorem superUniform_of_flowOk {t : ℚ} (hwt : P.weightSpec = .fixed t) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) (hcut : ∀ i, P.stage1Cutoff i = .prefixed) (hfl : P.FlowOk) :
    ∀ i ∈ R.I0, SuperUniform R.law (fun ω => R.pvalue ω i) := by
  unfold Protocol.FlowOk at hfl
  cases hmode : P.stage2Mode with
  | cohorts =>
    simp only [hmode] at hfl
    exact R.superUniform_of_flowSeparated hwt ht0 ht1 hcut hfl R.d R.d_meas
  | logrankIncrements b =>
    simp only [hmode] at hfl
    obtain ⟨-, hb, -, -⟩ := hfl
    subst hb
    obtain ⟨hC, hM, hind⟩ := R.increments (by simp [Protocol.Increments, hmode])
    obtain ⟨g, hg, hd⟩ := R.decision hmode
    intro i hi
    show SuperUniform (R.μ₁ ⊗ₘ R.ν.comap R.d R.d_meas)
      (fun ω => R.toInvNormalData.pvalueWith P.weightSpec R.d ω i)
    rw [hwt]
    exact R.toInvNormalData.pvalueWith_superUniform_incr ht0 ht1 hi (R.cutoff i (hcut i))
      hg hd (hind i hi)

end InvNormalRealization

/-- An accepted inverse-normal combination has a fixed information fraction `0 ≤ t ≤ 1`. -/
theorem Protocol.exists_fixed_weightSpec {m : ℕ} {P : Protocol m} {w : WeightSpec}
    (hcomb : P.combination = .inverseNormal w) (hcmb : P.CombOk) :
    ∃ t : ℚ, P.weightSpec = .fixed t ∧ 0 ≤ t ∧ t ≤ 1 := by
  have hw : w.Ok := by unfold Protocol.CombOk at hcmb; rwa [hcomb] at hcmb
  cases w with
  | fixed t => exact ⟨t, by simp [Protocol.weightSpec, Combination.weightSpec, hcomb], hw⟩
  | interimChoice _ => exact hw.elim

/-- **Soundness, inverse-normal protocols.** If `checkProtocol P = []` then for **every**
    realization `R` of `P` and every set `R.I0` of true nulls, the closed test with the
    procedure's local tests rejects some true null with probability at most `alpha`.

    How each component of the checker's specification (`checkProtocol_eq_nil_iff`) is consumed:
    * `0 < alpha` is the nonnegativity of the level needed by every union bound;
      `alpha < 1` is a sanity condition on the declaration and is **not needed** for the bound
      (for `alpha ≥ 1` it is trivial);
    * closure: `ClosureSpec.weights_spec` gives, for the nonempty intersection `R.I0`, declared
      weights with a valid budget (coverage and budget; certification for a graph) — the
      budget `∑ W I0 ≤ 1` feeds `preCondError_lintegral_le`, and coverage is what makes the
      local test of `R.I0` the weighted-Bonferroni test rather than `Set.univ`;
    * combination: `WeightSpec.Ok` yields `t` with `0 ≤ t ≤ 1`, hence `√t² + √(1−t)² = 1`
      for `invNormal_law`, and rules out `interimChoice`;
    * cut-off: `R.cutoff` turns the realized stage-1 statistic into the fixed-design
      statistic at `δ₀`, which `null₁` makes `N(0,1)`;
    * information flow, disjoint cohorts: `R.flow` makes the stage-2 statistic independent of
      stage-1 data, so `flow_map_eq` turns the marginal `null₂` into the conditional law needed
      by `invNormal_law`;
    * information flow, log-rank increments: the declared statistic-only decision gives
      `R.decision`, and with `R.increments` `incr_joint_law` gives the product law of interim
      statistic and increment in the adaptive trial; the flow check also excludes reallocation
      and Fisher in this mode;
    * closure: for a co-primary claim the local test lies inside the Bonferroni test with
      weight `1` on one hypothesis (`Protocol.localTest_subset_bonf`);
    * `reallocate`: through `adaptive_graph_fwer_le` with the pre-planned conditional error
      `R.cep`; otherwise through `adaptive_graph_nonadaptive_fwer_le`.

    *Out of scope*: whether the stated `N(0,1)` laws are accurate for the real endpoint (e.g.
    asymptotic normality), operational bias, missing data, software correctness, and whether
    the declared cohorts/cut-offs describe what the analysis actually does. -/
theorem protocol_sound_invNormal {m : ℕ} (P : Protocol m) {w : WeightSpec}
    (hcomb : P.combination = .inverseNormal w) (hbonf : P.closure.isBonfLike = true)
    (hcheck : checkProtocol P = [])
    {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]
    (R : InvNormalRealization P Ω₁ Ω₂ D) :
    R.law (ClosedRejectsSome R.localTests R.I0) ≤ ENNReal.ofReal (P.alpha : ℝ) := by
  haveI := R.isProb
  haveI := R.isMarkov
  obtain ⟨⟨hα0, _hα1⟩, hcl, hcmb, hcut, hfl, -, -⟩ := (checkProtocol_eq_nil_iff P).1 hcheck
  obtain ⟨t, hwt, ht0, ht1⟩ := Protocol.exists_fixed_weightSpec hcomb hcmb
  have hα : (0 : ℝ) ≤ P.alpha := by exact_mod_cast hα0.le
  rcases R.I0.eq_empty_or_nonempty with hI | hI
  · exact R.law_closedRejectsSome_of_eq_empty _ hI _
  obtain ⟨wt, hwtd, hw0, hw1⟩ := ClosureSpec.weights_spec (cl := P.closure) hcl hbonf hI
  have hW0 : ∀ j ∈ R.I0, 0 ≤ P.wReal R.I0 j := by
    intro j hj
    simp only [Protocol.wReal, hwtd]
    exact_mod_cast hw0 j hj
  have hW1 : ∑ j ∈ R.I0, P.wReal R.I0 j ≤ 1 := by
    simp only [Protocol.wReal, hwtd]
    exact_mod_cast hw1
  by_cases hre : P.Reallocates
  · have hsep := Protocol.flowSeparated_of_flowOk hfl (Or.inl hre)
    have hloc : R.localTests = R.adapted := by simp [InvNormalRealization.localTests, hre]
    rw [hloc]
    exact adaptive_graph_fwer_le hα hW0 hW1
      (measurableSet_bonfLocal (fun j =>
        R.toInvNormalData.measurable_pvalueWith P.weightSpec measurable_const j) _)
      (R.superUniform_of_flowSeparated hwt ht0 ht1 hcut hsep _ measurable_const)
      R.adapted R.adapted_meas (R.cep hre)
  · have hsuD := R.superUniform_of_flowOk hwt ht0 ht1 hcut hfl
    have hloc : R.localTests = P.localTest R.pvalue := by
      simp [InvNormalRealization.localTests, hre]
    rw [hloc]
    have hsubI := P.localTest_subset_bonf R.pvalue hI hwtd
    have hsub : ClosedRejectsSome (P.localTest R.pvalue) R.I0 ⊆
        ClosedRejectsSome (fun _ => bonfLocal (P.alpha : ℝ) P.wReal R.pvalue R.I0) R.I0 := by
      intro ω hω
      have h0 := hsubI (closedRejectsSome_subset _ _ hω)
      obtain ⟨i, hi, -⟩ := hω
      exact ⟨i, hi, fun _ _ => h0⟩
    exact (measure_mono hsub).trans (adaptive_graph_nonadaptive_fwer_le hα hW0 hW1
      (measurableSet_bonfLocal (fun j =>
        R.toInvNormalData.measurable_pvalueWith P.weightSpec R.d_meas j) _)
      hsuD _ rfl)

/-- **Subset monotonicity.** Any procedure whose rejections are among those of the closed test
    (for instance one that additionally withholds rejection of dropped or futile hypotheses, or
    applies further stopping rules) inherits the FWER bound of `protocol_sound_invNormal`. -/
theorem protocol_sound_invNormal_subset {m : ℕ} (P : Protocol m) {w : WeightSpec}
    (hcomb : P.combination = .inverseNormal w) (hbonf : P.closure.isBonfLike = true)
    (hcheck : checkProtocol P = [])
    {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]
    (R : InvNormalRealization P Ω₁ Ω₂ D) {E : Set (Ω₁ × Ω₂)}
    (hE : E ⊆ ClosedRejectsSome R.localTests R.I0) :
    R.law E ≤ ENNReal.ofReal (P.alpha : ℝ) :=
  (measure_mono hE).trans (protocol_sound_invNormal P hcomb hbonf hcheck R)

/-- **Graphical shortcut.** For a graph closure without reallocation, the graphical procedure
    itself (every rejection order) has type I error at most `alpha`
    (`rejectsSome_subset_closed`). -/
theorem protocol_sound_invNormal_graph {m : ℕ} (P : Protocol m) {w : WeightSpec} {s : State m}
    (hcomb : P.combination = .inverseNormal w) (hcl : P.closure = .graph s)
    (hre : ¬ P.Reallocates) (hcheck : checkProtocol P = [])
    {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]
    (R : InvNormalRealization P Ω₁ Ω₂ D) :
    R.law (RejectsSome (P.alpha : ℝ) s R.pvalue R.I0) ≤ ENNReal.ofReal (P.alpha : ℝ) := by
  obtain ⟨⟨hα0, -⟩, hok, -⟩ := (checkProtocol_eq_nil_iff P).1 hcheck
  rw [hcl] at hok
  have hcert := certifyFast_sound hok
  have hα : (0 : ℝ) ≤ P.alpha := by exact_mod_cast hα0.le
  have hbonf : P.closure.isBonfLike = true := by simp [hcl, ClosureSpec.isBonfLike]
  refine protocol_sound_invNormal_subset P hcomb hbonf hcheck R ?_
  have hW : P.wReal = graphW s := by
    funext J j
    simp [Protocol.wReal, hcl, ClosureSpec.weights, graphW]
  have hloc : R.localTests = bonfLocal (P.alpha : ℝ) (graphW s) R.pvalue := by
    funext J
    simp [InvNormalRealization.localTests, hre, Protocol.localTest, hcl, ClosureSpec.weights,
      ClosureSpec.isCoPrimary, hW]
  rw [hloc]
  exact rejectsSome_subset_closed hcert.1 hcert.2.1 hα _ _

/-- **Two-stage group-sequential inverse-normal soundness.**
    For an accepted protocol with explicit interim efficacy stopping boundaries `entries` and
    fixed information fraction `t`, the closed test whose local test of `H_J` rejects iff some
    `j ∈ J` with `w_j(J) > 0` crosses its interim boundary `c₁` or final boundary `c₂` controls
    strong FWER at `P.alpha` over every admitted realization. For a co-primary claim these local
    tests are those of a fixed sequence (weight `1` on the smallest index of `J`); the
    intersection–union procedure itself is covered by `protocol_sound_invNormal_gs_coPrimary`. -/
theorem protocol_sound_invNormal_gs {m : ℕ} (P : Protocol m) {t : ℚ}
    {entries : List (ℚ × ℚ × ℚ)}
    (hcomb : P.combination = .inverseNormal (.fixed t))
    (hgs : P.interimEfficacyStop = .boundaries entries)
    (hcheck : checkProtocol P = [])
    {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]
    (R : InvNormalRealization P Ω₁ Ω₂ D) :
    let gsLocal : Finset (Fin m) → Set (Ω₁ × Ω₂) := fun J =>
      match P.closure.weights J with
      | none => Set.univ
      | some w =>
        ⋃ j ∈ J.filter (fun j => decide (0 < w j)),
          match lookupGsBoundary entries (w j) with
          | none => Set.univ
          | some (c₁, c₂) =>
            {ω : Ω₁ × Ω₂ | (c₁ : ℝ) ≤ R.Z₁ (R.d ω.1) ω.1 j ∨
              (c₂ : ℝ) ≤ R.toInvNormalData.stat (.fixed t) R.d ω j}
    R.law (ClosedRejectsSome gsLocal R.I0) ≤ ENNReal.ofReal (P.alpha : ℝ) := by
  intro gsLocal
  haveI := R.isProb
  haveI := R.isMarkov
  obtain ⟨⟨hα0, _⟩, hcl, _, hcut, hfl, _, hgsOk⟩ := (checkProtocol_eq_nil_iff P).1 hcheck
  unfold Protocol.GsOk at hgsOk
  rw [hgs, hcomb] at hgsOk
  obtain ⟨-, -, -, hmode, hbonf, hcov, hbud⟩ := hgsOk
  have hsep : P.FlowSeparated := by
    unfold Protocol.FlowOk at hfl; rwa [hmode] at hfl
  rcases R.I0.eq_empty_or_nonempty with hI | hI
  · exact R.law_closedRejectsSome_of_eq_empty _ hI _
  obtain ⟨wt, hwtd, hw0, hw1⟩ := ClosureSpec.weights_spec (cl := P.closure) hcl hbonf hI
  refine le_trans (measure_mono (closedRejectsSome_subset gsLocal R.I0)) ?_
  change R.law (match P.closure.weights R.I0 with
    | none => Set.univ
    | some w =>
      ⋃ j ∈ R.I0.filter (fun j => decide (0 < w j)),
        match lookupGsBoundary entries (w j) with
        | none => Set.univ
        | some (c₁, c₂) =>
          {ω : Ω₁ × Ω₂ | (c₁ : ℝ) ≤ R.Z₁ (R.d ω.1) ω.1 j ∨
            (c₂ : ℝ) ≤ R.toInvNormalData.stat (.fixed t) R.d ω j}) ≤ _
  rw [hwtd]
  refine le_trans (measure_biUnion_finset_le _ _) ?_
  have hterm : ∀ j ∈ R.I0.filter (fun j => decide (0 < wt j)),
      R.law (match lookupGsBoundary entries (wt j) with
        | none => Set.univ
        | some (c₁, c₂) =>
          {ω : Ω₁ × Ω₂ | (c₁ : ℝ) ≤ R.Z₁ (R.d ω.1) ω.1 j ∨
            (c₂ : ℝ) ≤ R.toInvNormalData.stat (.fixed t) R.d ω j}) ≤
      ENNReal.ofReal ((wt j * P.alpha : ℚ) : ℝ) := by
    intro j hj
    have hjI : j ∈ R.I0 := (Finset.mem_filter.1 hj).1
    have hpos : 0 < wt j := by simpa using (Finset.mem_filter.1 hj).2
    have hcovJ := hcov R.I0 hI
    simp only [optAll, hwtd] at hcovJ
    have hcovj := hcovJ j hjI hpos
    have hbudJ := hbud R.I0 hI
    simp only [optAll, hwtd] at hbudJ
    have hbudj := hbudJ j hjI hpos
    cases hlook : lookupGsBoundary entries (wt j) with
    | none => simp [optSome, hlook] at hcovj
    | some p =>
      rcases p with ⟨c₁, c₂⟩
      simp only [hlook] at hbudj
      have hbound : GroupSeq.gsUpperBound t c₁ c₂ ≤ wt j * P.alpha := hbudj
      have hZ₁m : Measurable (fun ω₁ => R.Z₁ R.δ₀ ω₁ j) :=
        (R.Z₁_meas j).comp (measurable_const.prodMk measurable_id)
      have hZ₂m : Measurable (fun ω : Ω₁ × Ω₂ => R.Z₂ (R.d ω.1) ω.1 ω.2 j) :=
        (R.Z₂_meas j).comp ((R.d_meas.comp measurable_fst).prodMk (measurable_fst.prodMk measurable_snd))
      have hcond : ∀ ω₁, ((R.ν.comap R.d R.d_meas) ω₁).map (fun ω₂ => R.Z₂ (R.d ω₁) ω₁ ω₂ j) =
          gaussianReal 0 1 := by
        intro ω₁
        rw [Kernel.comap_apply]
        have hGm : Measurable (fun ω : Ω₁ × Ω₂ => R.Z₂ (R.d ω₁) ω.1 ω.2 j) :=
          (R.Z₂_meas j).comp (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
        rw [← flow_map_eq (μ₁ := R.μ₁) hGm (fun ω₁' ω₁'' ω₂ => R.flow hsep (R.d ω₁) ω₁' ω₁'' ω₂ j) ω₁]
        exact R.null₂ j hjI _
      have hset : {ω : Ω₁ × Ω₂ | (c₁ : ℝ) ≤ R.Z₁ (R.d ω.1) ω.1 j ∨
            (c₂ : ℝ) ≤ R.toInvNormalData.stat (.fixed t) R.d ω j} =
          {ω : Ω₁ × Ω₂ | (c₁ : ℝ) ≤ R.Z₁ R.δ₀ ω.1 j ∨
            (c₂ : ℝ) ≤ Real.sqrt (t : ℝ) * R.Z₁ R.δ₀ ω.1 j +
              Real.sqrt (1 - (t : ℝ)) * R.Z₂ (R.d ω.1) ω.1 ω.2 j} := by
        ext ω
        simp only [InvNormalData.stat, InvNormalData.tOf, mem_ofPred_eq]
        rw [R.cutoff j (hcut j) (R.d ω.1) R.δ₀ ω.1]
      dsimp only
      rw [hset]
      exact invNormal_gs_le hZ₁m (R.null₁ j hjI R.δ₀) hZ₂m hcond hbound
  calc ∑ j ∈ R.I0.filter (fun j => decide (0 < wt j)), R.law _
      ≤ ∑ j ∈ R.I0.filter (fun j => decide (0 < wt j)), ENNReal.ofReal ((wt j * P.alpha : ℚ) : ℝ) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ R.I0, ENNReal.ofReal ((wt j * P.alpha : ℚ) : ℝ) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ENNReal.ofReal (∑ j ∈ R.I0, ((wt j * P.alpha : ℚ) : ℝ)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro j hj
        have h1 : (0 : ℝ) ≤ (wt j : ℝ) := by exact_mod_cast hw0 j hj
        have h2 : (0 : ℝ) ≤ (P.alpha : ℝ) := by exact_mod_cast hα0.le
        push_cast; exact mul_nonneg h1 h2
    _ ≤ ENNReal.ofReal (P.alpha : ℝ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hsum : (∑ j ∈ R.I0, ((wt j * P.alpha : ℚ) : ℝ)) =
            (∑ j ∈ R.I0, (wt j : ℝ)) * (P.alpha : ℝ) := by
          simp_rw [Rat.cast_mul]; rw [← Finset.sum_mul]
        rw [hsum]
        have hw1r : (∑ j ∈ R.I0, (wt j : ℝ)) ≤ 1 := by exact_mod_cast hw1
        have hαr : (0 : ℝ) ≤ (P.alpha : ℝ) := by exact_mod_cast hα0.le
        nlinarith

/-- **Co-primary group-sequential soundness.**
    For an accepted co-primary protocol with explicit interim efficacy boundaries, let
    `(c₁, c₂)` be the boundaries declared for local weight `1`. The intersection–union ("all must
    win") procedure rejects all hypotheses together iff *every* hypothesis crosses its interim
    boundary `c₁` or its final boundary `c₂`, and rejects nothing otherwise; as a closed test its
    local test of every `H_J` is that event. This event lies inside the local test of
    `protocol_sound_invNormal_gs` (the smallest index of `J` crosses), so the procedure controls
    strong FWER at `P.alpha` over every admitted realization. -/
theorem protocol_sound_invNormal_gs_coPrimary {m : ℕ} (P : Protocol m) {t : ℚ}
    {entries : List (ℚ × ℚ × ℚ)} {c₁ c₂ : ℚ}
    (hcomb : P.combination = .inverseNormal (.fixed t))
    (hgs : P.interimEfficacyStop = .boundaries entries)
    (hcl : P.closure = .coPrimary)
    (hb : lookupGsBoundary entries 1 = some (c₁, c₂))
    (hcheck : checkProtocol P = [])
    {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]
    (R : InvNormalRealization P Ω₁ Ω₂ D) :
    let allCross : Set (Ω₁ × Ω₂) := {ω | ∀ j, (c₁ : ℝ) ≤ R.Z₁ (R.d ω.1) ω.1 j ∨
        (c₂ : ℝ) ≤ R.toInvNormalData.stat (.fixed t) R.d ω j}
    R.law (ClosedRejectsSome (fun _ => allCross) R.I0) ≤ ENNReal.ofReal (P.alpha : ℝ) := by
  intro allCross
  refine le_trans (measure_mono ?_) (protocol_sound_invNormal_gs P hcomb hgs hcheck R)
  rintro ω ⟨i, hi, hω⟩
  refine ⟨i, hi, fun J hiJ => ?_⟩
  have hJ : J.Nonempty := ⟨i, hiJ⟩
  have hall : ω ∈ allCross := hω J hiJ
  have hw : coPrimaryW J (J.min' hJ) = 1 := by
    simp [coPrimaryW, Finset.coe_min' hJ]
  simp only [hcl, ClosureSpec.weights]
  refine Set.mem_biUnion (x := J.min' hJ) ?_ ?_
  · simp [J.min'_mem hJ, hw]
  · rw [hw, hb]
    exact hall (J.min' hJ)

/-- **Closed Simes soundness under PRDS.**
    For an accepted inverse-normal protocol with `closure = .simes`, if the combined p-values
    satisfy PRDS on the true-null set `R.I0`, then closed Simes testing controls strong FWER
    at `P.alpha`. -/
theorem protocol_sound_invNormal_simes {m : ℕ} (P : Protocol m) {w : WeightSpec}
    (hcomb : P.combination = .inverseNormal w) (hcl : P.closure = .simes)
    (hcheck : checkProtocol P = [])
    {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]
    (R : InvNormalRealization P Ω₁ Ω₂ D)
    (hprds : PRDS R.law R.pvalue R.I0) :
    R.law (ClosedRejectsSome (simesLocal (P.alpha : ℝ) R.pvalue) R.I0) ≤
      ENNReal.ofReal (P.alpha : ℝ) := by
  haveI := R.isProb
  haveI := R.isMarkov
  obtain ⟨⟨hα0, _⟩, _, hcmb, hcut, hfl, -, -⟩ := (checkProtocol_eq_nil_iff P).1 hcheck
  obtain ⟨t, hwt, ht0, ht1⟩ := Protocol.exists_fixed_weightSpec hcomb hcmb
  have hsuD := R.superUniform_of_flowOk hwt ht0 ht1 hcut hfl
  have hpm : ∀ j, Measurable (fun ω => R.pvalue ω j) := fun j =>
    R.toInvNormalData.measurable_pvalueWith P.weightSpec R.d_meas j
  exact adaptive_simes_closed_fwer_le hpm hsuD hprds (by exact_mod_cast hα0)

/-- **Closed equicorrelated Dunnett soundness.**
    For an accepted inverse-normal protocol with `closure = .dunnett ρ crits`, if the combined
    z-statistics satisfy `EquicorrelatedDunnett` on `R.I0` with correlation `ρ`, then closed
    Dunnett testing controls strong FWER at `P.alpha`. -/
theorem protocol_sound_invNormal_dunnett {m : ℕ} (P : Protocol m) {w : WeightSpec}
    {ρ : ℚ} {crits : List (ℕ × ℚ)}
    (hcomb : P.combination = .inverseNormal w) (hcl : P.closure = .dunnett ρ crits)
    (hcheck : checkProtocol P = [])
    {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]
    (R : InvNormalRealization P Ω₁ Ω₂ D)
    (hdun : EquicorrelatedDunnett R.law
      (fun ω j => R.toInvNormalData.stat P.weightSpec R.d ω j) R.I0 (ρ : ℝ)) :
    let dOf : Finset (Fin m) → ℚ := fun J =>
      ((crits.find? fun e => decide (e.1 = J.card)).map (·.2)).getD 0
    R.law (ClosedRejectsSome
      (dunnettLocal (fun ω j => R.toInvNormalData.stat P.weightSpec R.d ω j) (fun J => (dOf J : ℝ)))
      R.I0) ≤ ENNReal.ofReal (P.alpha : ℝ) := by
  haveI := R.isProb
  haveI := R.isMarkov
  obtain ⟨_, hclOk, _, _, _, hnb, _⟩ := (checkProtocol_eq_nil_iff P).1 hcheck
  rw [hcl] at hclOk
  unfold ClosureSpec.Ok at hclOk
  unfold Protocol.NonBonfOk at hnb
  rw [hcl] at hnb
  obtain ⟨_, _, hcov⟩ := hclOk
  obtain ⟨_, _, _, hbud⟩ := hnb
  refine adaptive_dunnett_closed_fwer_le hdun ?_
  intro hI
  have hk_pos : 0 < R.I0.card := Finset.card_pos.2 hI
  have hk_le : R.I0.card ≤ m := by
    calc R.I0.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  set kFin : Fin m := ⟨R.I0.card - 1, by omega⟩
  have hk_eq : kFin.1 + 1 = R.I0.card := by dsimp only [kFin]; omega
  obtain ⟨e, he, he1, _⟩ := hcov kFin
  have hsome : (crits.find? fun e => decide (e.1 = R.I0.card)).isSome :=
    List.find?_isSome.2 ⟨e, he, by simp [he1, hk_eq]⟩
  obtain ⟨e', he'⟩ := Option.isSome_iff_exists.1 hsome
  have hmap : ((crits.find? fun e => decide (e.1 = kFin.1 + 1)).map (·.2)) = some e'.2 := by
    rw [hk_eq, he']; rfl
  have hle := hbud kFin
  simp only [optAll, hmap] at hle
  rw [hk_eq] at hle
  simpa [he'] using hle

end InvNormal

/-! ### Realizations of a Fisher (Bauer–Köhne) protocol -/

section Fisher

variable {m : ℕ} {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]

/-- A realization of the Bauer–Köhne protocol `P`; the structure mirrors `InvNormalRealization`
    and every check changes the admitted realizations in the same way:
    `cutoff` is conditional on `stage1Cutoff i = prefixed`, `flow` on `P.FlowSeparated`, and
    `stage2_valid` is only *marginal* validity under `μ₁ ⊗ ν δ`. The hypothesis index set is
    `Fin m` and `I0` an arbitrary set of true nulls: with `m ≥ 2` (the `fisher_multi_hypothesis`
    violation) several nulls can be tested at level `alpha` each and the family-wise error can
    reach `m · alpha`; with `m = 1` there is at most one true null. If the protocol declares
    `reallocate` (`P.Reallocates`, the `fisher_reallocation_unsupported` violation) the realized
    rejection region is the arbitrary interim-decided `adapted` set: there is no conditional
    error theory for it in the library, hence no analogue of `InvNormalRealization.cep` and no
    bound; otherwise it is the pre-planned Bauer–Köhne region. -/
structure FisherRealization (P : Protocol m) (Ω₁ Ω₂ D : Type*) [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] [MeasurableSpace D] where
  μ₁ : Measure Ω₁
  d : Ω₁ → D
  ν : Kernel D Ω₂
  p₁ : D → Ω₁ → Fin m → ℝ
  q₂ : D → Ω₁ → Ω₂ → Fin m → ℝ
  I0 : Finset (Fin m)
  isProb : IsProbabilityMeasure μ₁
  isMarkov : IsMarkovKernel ν
  d_meas : Measurable d
  p₁_meas : ∀ i, Measurable (fun p : D × Ω₁ => p₁ p.1 p.2 i)
  q₂_meas : ∀ i, Measurable (fun p : D × Ω₁ × Ω₂ => q₂ p.1 p.2.1 p.2.2 i)
  cutoff : ∀ i, P.stage1Cutoff i = .prefixed → ∀ δ δ' ω₁, p₁ δ ω₁ i = p₁ δ' ω₁ i
  flow : P.FlowSeparated → ∀ δ ω₁ ω₁' ω₂ i, q₂ δ ω₁ ω₂ i = q₂ δ ω₁' ω₂ i
  stage1_unif : ∀ i ∈ I0, ∀ δ, μ₁.map (fun ω₁ => p₁ δ ω₁ i) = unif01
  stage2_valid : ∀ i ∈ I0, ∀ δ, SuperUniform (μ₁.prod (ν δ)) (fun ω => q₂ δ ω.1 ω.2 i)
  /-- The rejection region of the adapted (reallocated) test decided at the interim; it is used
      only when `P.Reallocates`. -/
  adapted : Set (Ω₁ × Ω₂)
  adapted_meas : MeasurableSet adapted

namespace FisherRealization

variable {P : Protocol m} (R : FisherRealization P Ω₁ Ω₂ D)

/-- The realized stage-2 kernel `ω₁ ↦ ν (d ω₁)`. -/
noncomputable abbrev kernel : Kernel Ω₁ Ω₂ := R.ν.comap R.d R.d_meas

/-- The realized law of the whole trial. -/
noncomputable abbrev law : Measure (Ω₁ × Ω₂) := R.μ₁ ⊗ₘ R.kernel

/-- The Bauer–Köhne rejection region of hypothesis `i` on the realized statistics. -/
def rejects (a₁ a₀ c : ℝ) (i : Fin m) : Set (Ω₁ × Ω₂) :=
  bkReject a₁ a₀ c (fun ω₁ => R.p₁ (R.d ω₁) ω₁ i) (fun ω₁ ω₂ => R.q₂ (R.d ω₁) ω₁ ω₂ i)

/-- Some true null is rejected by the pre-planned Bauer–Köhne test. -/
def bkRegion (a₁ a₀ c : ℝ) : Set (Ω₁ × Ω₂) := ⋃ i ∈ R.I0, R.rejects a₁ a₀ c i

/-- Some true null is rejected: the interim-decided `adapted` region if the protocol declares
    `reallocate`, the Bauer–Köhne region otherwise. -/
def rejectSome (a₁ a₀ c : ℝ) : Set (Ω₁ × Ω₂) :=
  if P.Reallocates then R.adapted else R.bkRegion a₁ a₀ c

theorem rejectSome_of_not (h : ¬ P.Reallocates) (a₁ a₀ c : ℝ) :
    R.rejectSome a₁ a₀ c = R.bkRegion a₁ a₀ c := by
  simp [rejectSome, h]

end FisherRealization

/-- **Soundness, Bauer–Köhne Fisher protocols.** If `checkProtocol P = []` then for every
    realization the probability that some true null is rejected is at most `alpha`.

    How each component of the specification is consumed:
    * `0 < alpha`: the level is nonnegative (`alpha < 1` is a sanity condition, **not needed**
      for the bound);
    * closure: `ClosureSpec.weights_spec` (coverage of the full intersection, budget) gives
      `closure.mass ≤ 1`, so the checked budget `α₁ + c·logUpper(α₀/α₁) ≤ alpha · mass`
      implies `≤ alpha`;
    * combination: `¬ reallocate` selects the Bauer–Köhne branch of `R.rejectSome` (a declared
      reallocation leaves the arbitrary `adapted` region, which has no bound); `m = 1` makes
      `Fin m` a subsingleton, so all true nulls are one hypothesis and the union over `I0` is a
      single Bauer–Köhne region; `0 < c ≤ α₁ < α₀ ≤ 1` and the budget feed `bauerKoehne_level`
      (with `log_le_logUpper`);
    * cut-off: `R.cutoff` turns the realized stage-1 p-value into the fixed-design p-value,
      uniform by `stage1_unif`;
    * information flow: `R.flow` makes `q₂` independent of stage-1 data, so `flow_superUniform`
      turns the marginal `stage2_valid` into conditional super-uniformity for
      `bauerKoehne_level`.

    *Out of scope*: validity of the stated `p₁`/`q₂` laws for the real endpoint, operational
    bias, missing data, software correctness, and whether the declarations describe the
    analysis. -/
theorem protocol_sound_fisher {m : ℕ} (P : Protocol m) {a₁ a₀ c : ℚ}
    (hcomb : P.combination = .fisher a₁ a₀ c) (hcheck : checkProtocol P = [])
    {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]
    (R : FisherRealization P Ω₁ Ω₂ D) :
    R.law (R.rejectSome (a₁ : ℝ) (a₀ : ℝ) (c : ℝ)) ≤ ENNReal.ofReal (P.alpha : ℝ) := by
  have := R.isProb
  have := R.isMarkov
  obtain ⟨⟨hα0, _hα1⟩, hcl, hcmb, hcut, hfl, -⟩ := (checkProtocol_eq_nil_iff P).1 hcheck
  have hcmb' : P.combination.Ok m (P.alpha * P.closure.mass) (decide P.Reallocates) := hcmb
  rw [hcomb] at hcmb'
  obtain ⟨hm, ⟨hc, hca, h10, h01⟩, hbud, hre⟩ := hcmb'
  have hre' : ¬ P.Reallocates := by simpa using hre
  rw [R.rejectSome_of_not hre']
  have hflow := R.flow (Protocol.flowSeparated_of_flowOk hfl
    (Or.inr (by simp [Combination.isInvNormal, hcomb])))
  subst hm
  have hmass : P.closure.mass ≤ 1 := by
    by_cases hb : P.closure.isBonfLike = true
    · obtain ⟨wt, hwtd, _, hw1⟩ :=
        ClosureSpec.weights_spec (cl := P.closure) hcl hb (J := Finset.univ) Finset.univ_nonempty
      simp only [ClosureSpec.mass, hwtd]
      exact hw1
    · cases hcl' : P.closure <;>
        simp [hcl', ClosureSpec.isBonfLike, ClosureSpec.mass, ClosureSpec.weights] at hb ⊢
  have hbud' : a₁ + c * logUpper (a₀ / a₁) ≤ P.alpha :=
    hbud.trans (mul_le_of_le_one_right hα0.le hmass)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hca' : (c : ℝ) ≤ a₁ := by exact_mod_cast hca
  have h10' : (a₁ : ℝ) < a₀ := by exact_mod_cast h10
  have h01' : (a₀ : ℝ) ≤ 1 := by exact_mod_cast h01
  have ha₁ : (0 : ℝ) < a₁ := hc'.trans_le hca'
  have hbud'' : (a₁ : ℝ) + c * (logUpper (a₀ / a₁) : ℝ) ≤ P.alpha := by exact_mod_cast hbud'
  have hratio : 1 ≤ a₀ / a₁ := (one_le_div (by exact_mod_cast ha₁)).2 h10.le
  have hlog : Real.log (a₀ : ℝ) - Real.log a₁ ≤ (logUpper (a₀ / a₁) : ℝ) := by
    rw [← Real.log_div (ha₁.trans h10').ne' ha₁.ne']
    have := log_le_logUpper hratio
    push_cast at this
    exact this
  have hlevel : (a₁ : ℝ) + c * (Real.log a₀ - Real.log a₁) ≤ P.alpha := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hc'.le]
  haveI : Nonempty Ω₁ := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h1 := measure_univ (μ := R.μ₁)
    rw [Set.univ_eq_empty_iff.2 h, measure_empty] at h1
    exact zero_ne_one h1
  set δ₁ : D := R.d (Classical.arbitrary Ω₁) with hδ₁
  have key : ∀ i ∈ R.I0,
      R.law (R.rejects (a₁ : ℝ) (a₀ : ℝ) (c : ℝ) i) ≤ ENNReal.ofReal (P.alpha : ℝ) := by
    intro i hi
    have hp₁m : Measurable (fun ω₁ => R.p₁ (R.d ω₁) ω₁ i) :=
      (R.p₁_meas i).comp (R.d_meas.prodMk measurable_id)
    have hmap : R.μ₁.map (fun ω₁ => R.p₁ (R.d ω₁) ω₁ i) = unif01 := by
      have : (fun ω₁ => R.p₁ (R.d ω₁) ω₁ i) = fun ω₁ => R.p₁ δ₁ ω₁ i := by
        funext ω₁; exact R.cutoff i (hcut i) _ _ _
      rw [this]
      exact R.stage1_unif i hi δ₁
    have hp₂ : CondSuperUniform R.kernel (fun ω₁ ω₂ => R.q₂ (R.d ω₁) ω₁ ω₂ i) := by
      intro ω₁ u
      rw [Kernel.comap_apply]
      exact flow_superUniform (μ₁ := R.μ₁) (G := fun ω₁' ω₂ => R.q₂ (R.d ω₁) ω₁' ω₂ i)
        (hflow (R.d ω₁) · · · i) (R.stage2_valid i hi (R.d ω₁)) ω₁ u
    have hp₂m : Measurable (fun ω : Ω₁ × Ω₂ => R.q₂ (R.d ω.1) ω.1 ω.2 i) :=
      (R.q₂_meas i).comp ((R.d_meas.comp measurable_fst).prodMk
        (measurable_fst.prodMk measurable_snd))
    exact bauerKoehne_level hp₁m hmap hp₂ hp₂m hc' hca' h10' h01' hlevel
  rcases R.I0.eq_empty_or_nonempty with hI | ⟨i₀, hi₀⟩
  · simp [FisherRealization.bkRegion, hI]
  · have hsub : R.bkRegion (a₁ : ℝ) (a₀ : ℝ) (c : ℝ) ⊆ R.rejects (a₁ : ℝ) (a₀ : ℝ) (c : ℝ) i₀ := by
      intro ω hω
      simp only [FisherRealization.bkRegion, mem_iUnion] at hω
      obtain ⟨i, _, h⟩ := hω
      rwa [Subsingleton.elim i₀ i]
    exact (measure_mono hsub).trans (key i₀ hi₀)

end Fisher

/-! ### The checks are necessary: protocols failing exactly one check, with inflating realizations

For two checks the inflation is exhibited below by a protocol whose **only** violation is that
check and a realization of that protocol, in the sense of `FisherRealization`, whose type I error
exceeds `alpha`. -/

section Necessity

/-- A single-hypothesis Bauer–Köhne protocol with level `1/20`, calibrated budget
    `α₁ + c·log(α₀/α₁) ≈ 0.04998`, in which the stage-2 statistic reuses the cohort `"A"` that
    the interim reads: its only violation is `info_leak`. -/
def leakProtocol : Protocol 1 where
  alpha := 1 / 20
  closure := .graph ⟨fun _ => 1, fun _ _ => 0⟩
  combination := .fisher (233 / 10000) (1 / 2) (87 / 10000)
  cohorts := ["A"]
  interimReads := ["A"]
  stage2Uses := ["A"]
  adaptations := []
  stage1Cutoff := fun _ => .prefixed

theorem leakProtocol_check : checkProtocol leakProtocol = [.infoLeak ["A"]] := by
  have h1 : (0 : ℚ) < 1 / 20 ∧ (1 / 20 : ℚ) < 1 := by norm_num
  have h2 : certifyFast (⟨fun _ => 1, fun _ _ => 0⟩ : State 1) = true := by decide +kernel
  have h3 : (233 / 10000 : ℚ) + (87 / 10000) * logUpper ((1 / 2) / (233 / 10000)) ≤
      (1 / 20 : ℚ) * (ClosureSpec.graph (⟨fun _ => 1, fun _ _ => 0⟩ : State 1)).mass := by
    decide +kernel
  have h4 : (0 : ℚ) < 87 / 10000 ∧ (87 / 10000 : ℚ) ≤ 233 / 10000 ∧
      (233 / 10000 : ℚ) < 1 / 2 ∧ (1 / 2 : ℚ) ≤ 1 := by norm_num
  have h5 : ¬ leakProtocol.Reallocates := by decide
  have h7 : ¬ ∀ c ∈ (["A"] : List String), c ∉ (["A"] : List String) := by decide
  unfold checkProtocol
  simp only [closureViolations, combViolations, cutoffViolations, flowViolations,
    nonBonfViolations, gsViolations, h5, ite_false]
  simp only [leakProtocol, h1, h2, h3, h4, h7, ite_true, ite_false,
    List.nil_append, List.append_nil]
  rfl

theorem leakProtocol_not_flowSeparated : ¬ leakProtocol.FlowSeparated := by decide

theorem leakProtocol_not_reallocates : ¬ leakProtocol.Reallocates := by decide

/-- The pipeline realization: stage 1 and stage 2 both use `p₁ ~ U[0,1]` (the stage-2 statistic
    `q₂ = p₁` is marginally uniform, so every field, including marginal `stage2_valid`, holds). -/
noncomputable def leakRealization : FisherRealization leakProtocol ℝ ℝ Unit where
  μ₁ := unif01
  d := fun _ => ()
  ν := Kernel.const Unit unif01
  p₁ := fun _ ω₁ _ => ω₁
  q₂ := fun _ ω₁ _ _ => ω₁
  I0 := Finset.univ
  isProb := inferInstance
  isMarkov := inferInstance
  d_meas := measurable_const
  p₁_meas := fun _ => measurable_snd
  q₂_meas := fun _ => measurable_fst.comp measurable_snd
  cutoff := fun _ _ _ _ _ => rfl
  flow := fun h => absurd h leakProtocol_not_flowSeparated
  stage1_unif := fun _ _ _ => by simpa using Measure.map_id
  stage2_valid := fun _ _ δ u => by
    have hset : {ω : ℝ × ℝ | ω.1 ≤ u} = Iic u ×ˢ (univ : Set ℝ) := by
      ext ω; simp
    simp only [Kernel.const_apply]
    rw [hset, Measure.prod_prod, measure_univ, mul_one]
    exact unif01_Iic_le u
  adapted := ∅
  adapted_meas := MeasurableSet.empty

/-- **The information-flow check is necessary.** `leakProtocol` has exactly one violation,
    `info_leak`, and its pipeline realization has type I error at least `9/100 > 1/20 = alpha`:
    the rejection region contains `p₁ ≤ 9/100` (early stop for `p₁ ≤ α₁`, otherwise
    `p₁² ≤ 81/10000 ≤ c`). -/
theorem flow_check_necessary :
    checkProtocol leakProtocol = [.infoLeak ["A"]] ∧
    ENNReal.ofReal (9 / 100) ≤ leakRealization.law (leakRealization.rejectSome
      ((233 / 10000 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) ((87 / 10000 : ℚ) : ℝ)) ∧
    ENNReal.ofReal (leakProtocol.alpha : ℝ) <
      leakRealization.law (leakRealization.rejectSome
        ((233 / 10000 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) ((87 / 10000 : ℚ) : ℝ)) := by
  have hker : leakRealization.kernel = Kernel.const ℝ unif01 := by
    ext ω s hs; simp [leakRealization, FisherRealization.kernel]
  have hsub : Iic (9 / 100 : ℝ) ×ˢ (univ : Set ℝ) ⊆ leakRealization.rejectSome
      ((233 / 10000 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) ((87 / 10000 : ℚ) : ℝ) := by
    rintro ⟨x, y⟩ ⟨hx, -⟩
    have hx' : x ≤ 9 / 100 := hx
    rw [leakRealization.rejectSome_of_not leakProtocol_not_reallocates]
    simp only [FisherRealization.bkRegion, FisherRealization.rejects, mem_iUnion]
    refine ⟨0, Finset.mem_univ _, ?_⟩
    show _ ∨ _
    simp only [leakRealization]
    push_cast
    by_cases h : x ≤ 233 / 10000
    · exact Or.inl h
    · push Not at h
      exact Or.inr ⟨h, by linarith, by nlinarith⟩
  have hlow : ENNReal.ofReal (9 / 100) ≤ leakRealization.law (leakRealization.rejectSome
      ((233 / 10000 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ) ((87 / 10000 : ℚ) : ℝ)) := by
    refine le_trans ?_ (measure_mono hsub)
    have : leakRealization.law = unif01.prod unif01 := by
      show unif01 ⊗ₘ leakRealization.kernel = _
      rw [hker, Measure.compProd_const]
    rw [this, Measure.prod_prod, measure_univ, mul_one, unif01_Iic_eq (by norm_num)]
  refine ⟨leakProtocol_check, hlow, lt_of_lt_of_le ?_ hlow⟩
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num [leakProtocol]

/-- A single-hypothesis Bauer–Köhne protocol (`α₁ = 1/25`, `α₀ = 1/10`, `c = 1/1000`, level
    `1/20`) whose stage-1 analysis cut-off depends on the interim design: its only violation
    is `stage1_cutoff_design_dependent`. -/
def cutoffProtocol : Protocol 1 where
  alpha := 1 / 20
  closure := .graph ⟨fun _ => 1, fun _ _ => 0⟩
  combination := .fisher (1 / 25) (1 / 10) (1 / 1000)
  cohorts := ["A", "B"]
  interimReads := ["A"]
  stage2Uses := ["B"]
  adaptations := []
  stage1Cutoff := fun _ => .afterInterim

theorem cutoffProtocol_not_reallocates : ¬ cutoffProtocol.Reallocates := by decide

theorem cutoffProtocol_check :
    checkProtocol cutoffProtocol = [.stage1CutoffDesignDependent 0] := by
  have h1 : (0 : ℚ) < 1 / 20 ∧ (1 / 20 : ℚ) < 1 := by norm_num
  have h2 : certifyFast (⟨fun _ => 1, fun _ _ => 0⟩ : State 1) = true := by decide +kernel
  have h3 : (1 / 25 : ℚ) + (1 / 1000) * logUpper ((1 / 10) / (1 / 25)) ≤
      (1 / 20 : ℚ) * (ClosureSpec.graph (⟨fun _ => 1, fun _ _ => 0⟩ : State 1)).mass := by
    decide +kernel
  have h4 : (0 : ℚ) < 1 / 1000 ∧ (1 / 1000 : ℚ) ≤ 1 / 25 ∧
      (1 / 25 : ℚ) < 1 / 10 ∧ (1 / 10 : ℚ) ≤ 1 := by norm_num
  have h5 : ¬ cutoffProtocol.Reallocates := cutoffProtocol_not_reallocates
  have h6 : ∀ c ∈ (["A"] : List String) ++ ["B"], c ∈ (["A", "B"] : List String) := by decide
  have h7 : ∀ c ∈ (["B"] : List String), c ∉ (["A"] : List String) := by decide
  unfold checkProtocol
  simp only [closureViolations, combViolations, cutoffViolations, flowViolations,
    nonBonfViolations, gsViolations, h5, ite_false]
  simp only [cutoffProtocol, h1, h2, h3, h4, h6, h7, ite_true, ite_false,
    List.nil_append, List.append_nil]
  rfl

/-- Realization with stage-1 data `(u, v)` (two independent uniforms) and the interim design
    `d = [u ≤ 1/2]`; the stage-1 p-value at design `true` is `u` and at design `false` is `v`
    (a design-dependent analysis cut-off), each uniform for a *fixed* design. The realized
    stage-1 p-value is `u` if `u ≤ 1/2` and `v` otherwise. -/
noncomputable def cutoffRealization : FisherRealization cutoffProtocol (ℝ × ℝ) ℝ Bool where
  μ₁ := unif01.prod unif01
  d := fun ω₁ => if ω₁.1 ≤ 1 / 2 then true else false
  ν := Kernel.const Bool unif01
  p₁ := fun δ ω₁ _ => cond δ ω₁.1 ω₁.2
  q₂ := fun _ _ ω₂ _ => ω₂
  I0 := Finset.univ
  isProb := inferInstance
  isMarkov := inferInstance
  d_meas := Measurable.ite (measurableSet_le measurable_fst measurable_const) measurable_const
    measurable_const
  p₁_meas := fun _ => by
    have : Measurable (fun p : Bool × (ℝ × ℝ) => cond p.1 p.2.1 p.2.2) := by
      refine measurable_from_prod_countable_right ?_
      intro b; cases b <;> simp [measurable_fst, measurable_snd]
    exact this
  q₂_meas := fun _ => measurable_snd.comp measurable_snd
  cutoff := fun i h => by simp [cutoffProtocol] at h
  flow := fun _ _ _ _ _ _ => rfl
  stage1_unif := fun _ _ δ => by
    cases δ
    · simp [Measure.map_snd_prod]
    · simp [Measure.map_fst_prod]
  stage2_valid := fun _ _ δ u => by
    have hset : {ω : (ℝ × ℝ) × ℝ | ω.2 ≤ u} = (univ : Set (ℝ × ℝ)) ×ˢ Iic u := by
      ext ω; simp
    simp only [Kernel.const_apply]
    rw [hset, Measure.prod_prod, measure_univ, one_mul]
    exact unif01_Iic_le u
  adapted := ∅
  adapted_meas := MeasurableSet.empty

/-- **The stage-1 cut-off check is necessary.** `cutoffProtocol` has exactly one violation,
    `stage1_cutoff_design_dependent`, and its realization has type I error at least
    `3/50 > 1/20 = alpha`: although the stage-1 p-value is uniform under each fixed design,
    the realized one is `u` if `u ≤ 1/2` and the fresh `v` otherwise, so
    `P(p̃ ≤ α₁) = α₁ (1 + 1/2) = 3/50`. -/
theorem cutoff_check_necessary :
    checkProtocol cutoffProtocol = [.stage1CutoffDesignDependent 0] ∧
    ENNReal.ofReal (3 / 50) ≤ cutoffRealization.law (cutoffRealization.rejectSome
      ((1 / 25 : ℚ) : ℝ) ((1 / 10 : ℚ) : ℝ) ((1 / 1000 : ℚ) : ℝ)) ∧
    ENNReal.ofReal (cutoffProtocol.alpha : ℝ) <
      cutoffRealization.law (cutoffRealization.rejectSome
        ((1 / 25 : ℚ) : ℝ) ((1 / 10 : ℚ) : ℝ) ((1 / 1000 : ℚ) : ℝ)) := by
  have hker : cutoffRealization.kernel = Kernel.const (ℝ × ℝ) unif01 := by
    ext ω s hs; simp [cutoffRealization, FisherRealization.kernel]
  set A : Set (ℝ × ℝ) := (Iic (1 / 25 : ℝ) ×ˢ (univ : Set ℝ)) ∪ (Ioi (1 / 2 : ℝ) ×ˢ Iic (1 / 25 : ℝ))
    with hA
  have hsub : A ×ˢ (univ : Set ℝ) ⊆ cutoffRealization.rejectSome
      ((1 / 25 : ℚ) : ℝ) ((1 / 10 : ℚ) : ℝ) ((1 / 1000 : ℚ) : ℝ) := by
    rintro ⟨⟨x, y⟩, z⟩ ⟨hxy, -⟩
    rw [cutoffRealization.rejectSome_of_not cutoffProtocol_not_reallocates]
    simp only [FisherRealization.bkRegion, FisherRealization.rejects, mem_iUnion]
    refine ⟨0, Finset.mem_univ _, ?_⟩
    show _ ∨ _
    push_cast
    by_cases h : x ≤ 1 / 2
    · have hx : x ≤ 1 / 25 := by
        rcases hxy with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact h1
        · have h1' : 1 / 2 < x := h1
          exact absurd h h1'.not_ge
      left
      have hc : cond (if x ≤ 1 / 2 then true else false) x y = x := by rw [if_pos h]; rfl
      show cond (if x ≤ 1 / 2 then true else false) x y ≤ _
      rw [hc]; exact hx
    · push Not at h
      have hy : y ≤ 1 / 25 := by
        rcases hxy with ⟨h1, -⟩ | ⟨-, h1⟩
        · have h1' : x ≤ 1 / 25 := h1
          linarith
        · exact h1
      left
      have hc : cond (if x ≤ 1 / 2 then true else false) x y = y := by
        rw [if_neg (not_le.2 h)]; rfl
      show cond (if x ≤ 1 / 2 then true else false) x y ≤ _
      rw [hc]; exact hy
  have hAm : unif01.prod unif01 A = ENNReal.ofReal (3 / 50) := by
    have hdj : Disjoint (Iic (1 / 25 : ℝ) ×ˢ (univ : Set ℝ))
        (Ioi (1 / 2 : ℝ) ×ˢ Iic (1 / 25 : ℝ)) := by
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ ⟨hx, _⟩ ⟨hx', _⟩
      simp only [mem_Iic, mem_Ioi] at hx hx'
      linarith
    rw [hA, measure_union hdj (measurableSet_Ioi.prod measurableSet_Iic), Measure.prod_prod,
      Measure.prod_prod, measure_univ, mul_one, unif01_Iic_eq (by norm_num),
      unif01_Ioi_eq (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    congr 1; norm_num
  have hlow : ENNReal.ofReal (3 / 50) ≤ cutoffRealization.law (cutoffRealization.rejectSome
      ((1 / 25 : ℚ) : ℝ) ((1 / 10 : ℚ) : ℝ) ((1 / 1000 : ℚ) : ℝ)) := by
    refine le_trans ?_ (measure_mono hsub)
    have : cutoffRealization.law = (unif01.prod unif01).prod unif01 := by
      show (unif01.prod unif01) ⊗ₘ cutoffRealization.kernel = _
      rw [hker, Measure.compProd_const]
    rw [this, Measure.prod_prod, measure_univ, mul_one, hAm]
  refine ⟨cutoffProtocol_check, hlow, lt_of_lt_of_le ?_ hlow⟩
  rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  norm_num [cutoffProtocol]

end Necessity

/-! ### Every witness theorem exists -/

private theorem witnesses_exist : True := by
  have _ := @dataDependentWeights_inflates
  have _ := @pipeline_inflates
  have _ := @omitClosure_fwer_inflates
  have _ := @certifyFast_sound
  have _ := @invNormal_law.{0, 0}
  have _ := @bauerKoehne_le.{0, 0}
  have _ := @bauerKoehne_level.{0, 0}
  have _ := @fwer_le.{0}
  have _ := @preCondError_lintegral_le.{0, 0}
  have _ := @flow_check_necessary
  have _ := @cutoff_check_necessary
  have _ := @protocol_sound_invNormal.{0, 0, 0}
  have _ := @protocol_sound_invNormal_gs.{0, 0, 0}
  have _ := @protocol_sound_invNormal_simes.{0, 0, 0}
  have _ := @protocol_sound_invNormal_dunnett.{0, 0, 0}
  have _ := @protocol_sound_fisher.{0, 0, 0}
  have _ := @invNormal_gs_le.{0, 0}
  have _ := @adaptive_simes_closed_fwer_le.{0, 0}
  have _ := @adaptive_dunnett_closed_fwer_le.{0, 0}
  have _ := @Dunnett.dunnett_integral_le_upper
  trivial

end AdaptCert
