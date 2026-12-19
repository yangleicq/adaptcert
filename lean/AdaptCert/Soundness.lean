import AdaptCert.Graph
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# AdaptCert.Soundness

Strong control of the family-wise error rate by a certified weighted-Bonferroni graph.

* `ValidRun α p s J run`: `run` is a sequence of rejections the graphical procedure may make on the
  p-value vector `p` at level `α`, starting from graph `s` with hypotheses `J` not yet rejected:
  each rejected `H_j` is still in play and has `p_j ≤ α w_j` in the current graph, which is then
  updated by `remove`. Every rejection order is allowed, so the result covers every
  implementation of the procedure, whatever order it rejects in.
* `run_rejects_null`: deterministic core. If `Commutes` and `Mono` hold and `I0 ⊆ J`, a run that
  rejects some `H_i`, `i ∈ I0`, forces `p_i ≤ α w_i(I0)` for some `i ∈ I0`, where `w(I0)` is the
  graph of the intersection `H_{I0}` (it does not depend on the data).
* `fwer_le`: for any measure `μ` and any set `I0` of true nulls whose p-values are marginally
  super-uniform (no assumption on their joint law), the outer measure of
  "some run rejects a true null" is at most `α`. This is strong FWER control: it holds for every
  configuration `I0` of true and false hypotheses.
-/

open MeasureTheory Set

namespace AdaptCert

variable {m : ℕ}

/-- `run` is a sequence of rejections the graphical procedure can make on `p` at level `α`. -/
def ValidRun (α : ℝ) (p : Fin m → ℝ) : State m → Finset (Fin m) → List (Fin m) → Prop
  | _, _, [] => True
  | s, J, j :: rest => j ∈ J ∧ p j ≤ α * (s.w j : ℝ) ∧ ValidRun α p (remove s j) (J.erase j) rest

/-- `Mono` propagates from single removals to the removal of any superset difference. -/
theorem mono_chain {s0 : State m} (hm : Mono s0) {I : Finset (Fin m)} {i : Fin m} (hi : i ∈ I) :
    ∀ (n : ℕ) (J : Finset (Fin m)), (J \ I).card = n → I ⊆ J →
      (stateOf s0 J).w i ≤ (stateOf s0 I).w i := by
  intro n
  induction n with
  | zero =>
    intro J hc hIJ
    have hJI : J ⊆ I := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hc)
    rw [Finset.Subset.antisymm hJI hIJ]
  | succ n ih =>
    intro J hc hIJ
    obtain ⟨j, hj⟩ : (J \ I).Nonempty := Finset.card_pos.mp (by omega)
    rw [Finset.mem_sdiff] at hj
    have hij : i ≠ j := fun h => hj.2 (h ▸ hi)
    have hstep := hm J j hj.1 i (hIJ hi) hij
    have hc' : (J.erase j \ I).card = n := by
      rw [Finset.erase_sdiff_comm, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr hj), hc]
      rfl
    have hIJ' : I ⊆ J.erase j := fun x hx => Finset.mem_erase.mpr ⟨fun h => hj.2 (h ▸ hx), hIJ hx⟩
    exact hstep.trans (ih (J.erase j) hc' hIJ')

theorem mono_subset {s0 : State m} (hm : Mono s0) {I J : Finset (Fin m)} (hIJ : I ⊆ J) {i : Fin m}
    (hi : i ∈ I) : (stateOf s0 J).w i ≤ (stateOf s0 I).w i :=
  mono_chain hm hi _ J rfl hIJ

/-- Deterministic core: the first true null a run rejects is rejected at a weight no larger than
    its weight in the intersection graph of the true nulls. -/
theorem run_rejects_null {s0 : State m} (hc : Commutes s0) (hm : Mono s0) {α : ℝ} (hα : 0 ≤ α)
    (p : Fin m → ℝ) (I0 : Finset (Fin m)) :
    ∀ (run : List (Fin m)) (J : Finset (Fin m)), I0 ⊆ J →
      ValidRun α p (stateOf s0 J) J run → (∃ i ∈ run, i ∈ I0) →
      ∃ i ∈ I0, p i ≤ α * ((stateOf s0 I0).w i : ℝ) := by
  intro run
  induction run with
  | nil => intro J _ _ ⟨i, hi, _⟩; simp at hi
  | cons j rest ih =>
    intro J hIJ hv hrej
    obtain ⟨hjJ, hp, hrest⟩ := hv
    by_cases hj : j ∈ I0
    · refine ⟨j, hj, hp.trans (mul_le_mul_of_nonneg_left ?_ hα)⟩
      exact_mod_cast mono_subset hm hIJ hj
    · have hIJ' : I0 ⊆ J.erase j :=
        fun x hx => Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hx), hIJ hx⟩
      rw [(hc J j hjJ).eq] at hrest
      obtain ⟨i, hi, hiI⟩ := hrej
      have hi' : i ∈ rest := by
        rcases List.mem_cons.mp hi with h | h
        · exact absurd (h ▸ hiI) hj
        · exact h
      exact ih (J.erase j) hIJ' hrest ⟨i, hi', hiI⟩

/-- `X` is super-uniform under `μ`: `μ {X ≤ u} ≤ u` for every `u` (a valid p-value). -/
def SuperUniform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ u : ℝ, μ {ω | X ω ≤ u} ≤ ENNReal.ofReal u

/-- The event that the graphical procedure rejects at least one hypothesis of `I0` (in some
    rejection order) on the p-values `p ω`. -/
def RejectsSome {Ω : Type*} (α : ℝ) (s0 : State m) (p : Ω → Fin m → ℝ) (I0 : Finset (Fin m)) :
    Set Ω :=
  {ω | ∃ run, ValidRun α (p ω) s0 Finset.univ run ∧ ∃ i ∈ run, i ∈ I0}

/-- **Strong FWER control.** A certified graph rejects a true null with (outer) probability at
    most `α`, for every set `I0` of true nulls with super-uniform p-values and every joint law. -/
theorem fwer_le {Ω : Type*} [MeasurableSpace Ω] {s0 : State m} (hcert : Certified s0)
    {α : ℝ} (hα : 0 ≤ α) (μ : Measure Ω) (p : Ω → Fin m → ℝ) (I0 : Finset (Fin m))
    (hsu : ∀ i ∈ I0, SuperUniform μ (fun ω => p ω i)) :
    μ (RejectsSome α s0 p I0) ≤ ENNReal.ofReal α := by
  obtain ⟨hc, hm, hb⟩ := hcert
  set w := (stateOf s0 I0).w
  have hsub : RejectsSome α s0 p I0 ⊆ ⋃ i ∈ I0, {ω | p ω i ≤ α * (w i : ℝ)} := by
    rintro ω ⟨run, hv, hrej⟩
    rw [← stateOf_univ s0] at hv
    obtain ⟨i, hi, hle⟩ := run_rejects_null hc hm hα (p ω) I0 run Finset.univ
      (Finset.subset_univ _) hv hrej
    exact Set.mem_biUnion hi hle
  obtain ⟨hnn, hsum⟩ := hb I0
  calc μ (RejectsSome α s0 p I0)
      ≤ μ (⋃ i ∈ I0, {ω | p ω i ≤ α * (w i : ℝ)}) := measure_mono hsub
    _ ≤ ∑ i ∈ I0, μ {ω | p ω i ≤ α * (w i : ℝ)} := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ I0, ENNReal.ofReal (α * (w i : ℝ)) := Finset.sum_le_sum fun i hi => hsu i hi _
    _ = ENNReal.ofReal (∑ i ∈ I0, α * (w i : ℝ)) :=
        (ENNReal.ofReal_sum_of_nonneg fun i hi =>
          mul_nonneg hα (by exact_mod_cast hnn i hi)).symm
    _ ≤ ENNReal.ofReal α := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.mul_sum]
        have : (∑ i ∈ I0, (w i : ℝ)) ≤ 1 := by exact_mod_cast hsum
        nlinarith

/-- A p-value whose law is `U[0, 1]` is super-uniform. -/
theorem superUniform_of_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    (hX : Measurable X) (h : μ.map X = volume.restrict (Icc (0 : ℝ) 1)) : SuperUniform μ X := by
  intro u
  have hset : {ω | X ω ≤ u} = X ⁻¹' Iic u := rfl
  rw [hset, ← Measure.map_apply hX measurableSet_Iic, h,
    Measure.restrict_apply measurableSet_Iic]
  calc volume (Iic u ∩ Icc (0 : ℝ) 1) ≤ volume (Icc (0 : ℝ) u) :=
        measure_mono fun x hx => ⟨hx.2.1, hx.1⟩
    _ = ENNReal.ofReal u := by rw [Real.volume_Icc, sub_zero]

end AdaptCert
