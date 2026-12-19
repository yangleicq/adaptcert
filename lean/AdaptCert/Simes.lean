import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Fin
import AdaptCert.ConditionalError
import AdaptCert.AdaptiveClosure

/-!
# AdaptCert.Simes

Machine-checked proof of the **Simes (1986) intersection test** under **PRDS** (Positive Regression
Dependence on a Subset, Benjamini & Yekutieli 2001), and strong FWER control for closed Simes
testing (including Hommel's closed test for `m = 2` and adaptive closed Simes testing).

## Definitions
* `simesLocal α q J`: rejects `H_J` iff there exists `r ∈ {1, …, |J|}` such that at least `r`
  hypotheses `j ∈ J` have `q ω j ≤ (r / |J|) * α`. (Equivalent to `∃ r, p_(r) ≤ (r / |J|) * α`
  without needing to sort.)
* `PRDS μ q J`: for every `j ∈ J`, every `q`-decreasing measurable event `E` (making any p-value
  smaller can only add outcomes to `E`), and every `0 < u ≤ v`,
    `μ (E ∩ {q j ≤ v}) / v ≤ μ (E ∩ {q j ≤ u}) / u`.
  For uniform `q j`, this is literally `P(E | q j ≤ v) ≤ P(E | q j ≤ u)`.

## Main theorems
* `simes_le`: under `PRDS μ q J` and marginal super-uniformity of each `q j` (`j ∈ J`),
  `μ (simesLocal α q J) ≤ ENNReal.ofReal α`.
* `adaptive_simes_closed_fwer_le`: closed testing with Simes local tests controls strong FWER
  at `α` whenever the combined p-values are marginally super-uniform and satisfy PRDS on the
  true-null set `I₀`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace AdaptCert

section Simes

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- Number of hypotheses in `J` whose p-value at `ω` is at most `u`. -/
noncomputable def countLe (q : Ω → Fin m → ℝ) (J : Finset (Fin m)) (u : ℝ) (ω : Ω) : ℕ :=
  (J.filter fun j => q ω j ≤ u).card

/-- The Simes local test of intersection hypothesis `H_J` at level `α`: rejects iff there is
    `1 ≤ r ≤ |J|` such that at least `r` p-values in `J` are at most `(r / |J|) * α`. -/
def simesLocal (α : ℝ) (q : Ω → Fin m → ℝ) (J : Finset (Fin m)) : Set Ω :=
  {ω | ∃ r : ℕ, 1 ≤ r ∧ r ≤ J.card ∧ r ≤ (J.filter fun j => q ω j ≤ (r : ℝ) / (J.card : ℝ) * α).card}

/-- An event `E` is `q`-decreasing if lowering p-values preserves membership in `E`. -/
def IsDecreasingEvent (q : Ω → Fin m → ℝ) (E : Set Ω) : Prop :=
  ∀ ω ω', (∀ j, q ω' j ≤ q ω j) → ω ∈ E → ω' ∈ E

/-- **Positive Regression Dependence on a Subset (PRDS)** of p-values `q` on `J` under `μ`:
    for every `j ∈ J`, every `q`-decreasing measurable event `E`, and every `0 < u ≤ v`,
    `μ (E ∩ {q j ≤ v}) / v ≤ μ (E ∩ {q j ≤ u}) / u`.
    (For uniform `q j`, `μ {q j ≤ u} = u`, so this is `P(E | q j ≤ v) ≤ P(E | q j ≤ u)`.)
    Because it divides by the thresholds rather than by `μ {q j ≤ ·}`, the condition with
    `E = univ` and `v = 1` gives `μ {q j ≤ u} ≥ u μ {q j ≤ 1}`: for super-uniform p-values in
    `[0, 1]` it forces each `q j` (`j ∈ J`) to be exactly `U[0,1]`. For such p-values it follows
    from the usual PRDS condition (Benjamini & Yekutieli 2001); conservative or discrete
    p-values are not covered. -/
def PRDS (μ : Measure Ω) (q : Ω → Fin m → ℝ) (J : Finset (Fin m)) : Prop :=
  ∀ j ∈ J, ∀ E : Set Ω, MeasurableSet E → IsDecreasingEvent q E →
    ∀ u v : ℝ, 0 < u → u ≤ v →
      μ (E ∩ {ω | q ω j ≤ v}) / ENNReal.ofReal v ≤ μ (E ∩ {ω | q ω j ≤ u}) / ENNReal.ofReal u

lemma measurableSet_countLe_ge {q : Ω → Fin m → ℝ} (hq : ∀ j, Measurable (fun ω => q ω j))
    (J : Finset (Fin m)) (u : ℝ) (r : ℕ) :
    MeasurableSet {ω | r ≤ (J.filter fun j => q ω j ≤ u).card} := by
  have heq : {ω | r ≤ (J.filter fun j => q ω j ≤ u).card} =
      ⋃ S ∈ J.powerset.filter (fun S => r ≤ S.card), ⋂ j ∈ S, {ω | q ω j ≤ u} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_powerset, mem_iInter]
    constructor
    · intro h
      exact ⟨J.filter (fun j => q ω j ≤ u), ⟨Finset.filter_subset _ _, h⟩,
        fun j hj => (Finset.mem_filter.1 hj).2⟩
    · rintro ⟨S, ⟨hSJ, hrS⟩, hS⟩
      have hsub : S ⊆ J.filter (fun j => q ω j ≤ u) := fun j hj =>
        Finset.mem_filter.2 ⟨hSJ hj, hS j hj⟩
      exact le_trans hrS (Finset.card_le_card hsub)
  rw [heq]
  refine Finset.measurableSet_biUnion _ fun S _ => ?_
  refine Finset.measurableSet_biInter _ fun j _ => ?_
  exact measurableSet_le (hq j) measurable_const

lemma measurableSet_simesLocal {q : Ω → Fin m → ℝ} (hq : ∀ j, Measurable (fun ω => q ω j))
    (α : ℝ) (J : Finset (Fin m)) :
    MeasurableSet (simesLocal α q J) := by
  have heq : simesLocal α q J =
      ⋃ r ∈ Finset.Icc 1 J.card,
        {ω | r ≤ (J.filter fun j => q ω j ≤ (r : ℝ) / (J.card : ℝ) * α).card} := by
    ext ω
    simp only [simesLocal, mem_ofPred_eq, mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨r, h1, h2, h3⟩; exact ⟨r, ⟨h1, h2⟩, h3⟩
    · rintro ⟨r, ⟨h1, h2⟩, h3⟩; exact ⟨r, h1, h2, h3⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun r _ =>
    measurableSet_countLe_ge hq J ((r : ℝ) / (J.card : ℝ) * α) r

/-- The decreasing event `E_r`: there exists `s ≥ r` (with `s ≤ |J|`) where Simes rejects at `s`. -/
private def simesGe (α : ℝ) (q : Ω → Fin m → ℝ) (J : Finset (Fin m)) (r : ℕ) : Set Ω :=
  {ω | ∃ s : ℕ, r ≤ s ∧ s ≤ J.card ∧
    s ≤ (J.filter fun j => q ω j ≤ (s : ℝ) / (J.card : ℝ) * α).card}

private lemma simesGe_measurable {q : Ω → Fin m → ℝ} (hq : ∀ j, Measurable (fun ω => q ω j))
    (α : ℝ) (J : Finset (Fin m)) (r : ℕ) :
    MeasurableSet (simesGe α q J r) := by
  have heq : simesGe α q J r =
      ⋃ s ∈ Finset.Icc r J.card,
        {ω | s ≤ (J.filter fun j => q ω j ≤ (s : ℝ) / (J.card : ℝ) * α).card} := by
    ext ω
    simp only [simesGe, mem_ofPred_eq, mem_iUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨s, h1, h2, h3⟩; exact ⟨s, ⟨h1, h2⟩, h3⟩
    · rintro ⟨s, ⟨h1, h2⟩, h3⟩; exact ⟨s, h1, h2, h3⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun s _ =>
    measurableSet_countLe_ge hq J ((s : ℝ) / (J.card : ℝ) * α) s

private lemma simesGe_decreasing (α : ℝ) (q : Ω → Fin m → ℝ) (J : Finset (Fin m)) (r : ℕ) :
    IsDecreasingEvent q (simesGe α q J r) := by
  rintro ω ω' hle ⟨s, h1, h2, h3⟩
  refine ⟨s, h1, h2, le_trans h3 (Finset.card_le_card ?_)⟩
  intro j hj
  rw [Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, le_trans (hle j) hj.2⟩

private lemma simesGe_antitone (α : ℝ) (q : Ω → Fin m → ℝ) (J : Finset (Fin m)) {r₁ r₂ : ℕ}
    (h : r₁ ≤ r₂) : simesGe α q J r₂ ⊆ simesGe α q J r₁ := by
  rintro ω ⟨s, h1, h2, h3⟩
  exact ⟨s, le_trans h h1, h2, h3⟩

/-- **Simes' inequality under PRDS (Benjamini & Yekutieli 2001).**
    If the p-values `q` on a nonempty set `J` are marginally super-uniform and satisfy PRDS on `J`,
    then the Simes intersection test controls Type I error at `α`. -/
theorem simes_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {q : Ω → Fin m → ℝ} (hq : ∀ j, Measurable (fun ω => q ω j))
    {J : Finset (Fin m)} (hJ : J.Nonempty)
    (hsu : ∀ j ∈ J, SuperUniform μ (fun ω => q ω j))
    (hprds : PRDS μ q J) {α : ℝ} (hα : 0 < α) :
    μ (simesLocal α q J) ≤ ENNReal.ofReal α := by
  classical
  set k := J.card with hk_def
  have hk_pos : 0 < k := Finset.card_pos.2 hJ
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk_pos
  -- Partition `simesLocal = E_1` into disjoint layers `L_r = E_r \ E_{r+1}` for `r = 1, ..., k`.
  set E : ℕ → Set Ω := fun r => simesGe α q J r
  set L : ℕ → Set Ω := fun r => E r \ E (r + 1)
  have hE1 : simesLocal α q J = E 1 := rfl
  have hEk1 : E (k + 1) = ∅ := by
    ext ω; simp only [E, simesGe, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
    intro s ⟨h1, h2, _⟩; omega
  have hL_meas : ∀ r, MeasurableSet (L r) := fun r =>
    (simesGe_measurable hq α J r).diff (simesGe_measurable hq α J (r + 1))
  have hpart : E 1 = ⋃ r ∈ Finset.Icc 1 k, L r := by
    ext ω
    simp only [mem_iUnion, Finset.mem_Icc]
    constructor
    · intro h1
      -- Take the largest s ∈ [1, k] with ω ∈ E s
      have hne : ((Finset.Icc 1 k).filter fun r => ω ∈ E r).Nonempty :=
        ⟨1, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨le_rfl, hk_pos⟩, h1⟩⟩
      set r := ((Finset.Icc 1 k).filter fun r => ω ∈ E r).max' hne
      have hr_mem := Finset.mem_filter.1 (Finset.max'_mem _ hne)
      have hr_icc := Finset.mem_Icc.1 hr_mem.1
      refine ⟨r, hr_icc, hr_mem.2, ?_⟩
      intro hr1
      by_cases hlt : r < k
      · have hmem : r + 1 ∈ (Finset.Icc 1 k).filter fun r => ω ∈ E r :=
          Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, hr1⟩
        have hle := Finset.le_max' _ (r + 1) hmem
        omega
      · have hrk : r = k := by omega
        rw [hrk, hEk1] at hr1
        exact hr1
    · rintro ⟨r, ⟨hr1, _⟩, hrE, _⟩
      exact simesGe_antitone α q J hr1 hrE
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 k) : Set ℕ) L := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2 (simesGe_antitone α q J (by omega) h2.1)
    · exact h2.2 (simesGe_antitone α q J (by omega) h1.1)
  rw [hE1, hpart, measure_biUnion_finset hdisj (fun r _ => hL_meas r)]
  -- Step 1: On `L r`, at least `r` hypotheses in `J` satisfy `q j ≤ (r/k) α`.
  -- Hence `r * μ (L r) ≤ ∑ j ∈ J, μ (L r ∩ {q j ≤ (r/k) α})`.
  have hlayer : ∀ r ∈ Finset.Icc 1 k,
      μ (L r) ≤ ∑ j ∈ J, μ (L r ∩ {ω | q ω j ≤ (r : ℝ) / (k : ℝ) * α}) / (r : ℝ≥0∞) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have hr_ne0 : (r : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hr_ntop : (r : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top r
    simp_rw [ENNReal.div_eq_inv_mul]
    rw [← Finset.mul_sum, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hr_ne0) (Or.inl hr_ntop)]
    -- Integrate the pointwise indicator inequality `r * 1_{L r} ≤ ∑ j ∈ J, 1_{L r ∩ {q j ≤ (r/k) α}}`
    have hpt : ∀ ω, (L r).indicator (fun _ => (r : ℝ≥0∞)) ω ≤
        ∑ j ∈ J, (L r ∩ {ω | q ω j ≤ (r : ℝ) / (k : ℝ) * α}).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      by_cases hω : ω ∈ L r
      · rw [indicator_of_mem hω]
        -- Since ω ∈ E r \ E (r+1), the witness s for ω ∈ E r MUST satisfy s = r!
        obtain ⟨s, hrs, hsk, hcard⟩ := hω.1
        have hsr : s = r := by
          by_contra hne
          exact hω.2 ⟨s, by omega, hsk, hcard⟩
        subst hsr
        have hsum : (∑ j ∈ J, (L s ∩ {ω | q ω j ≤ (s : ℝ) / (k : ℝ) * α}).indicator
            (fun _ => (1 : ℝ≥0∞)) ω) =
            ((J.filter fun j => q ω j ≤ (s : ℝ) / (k : ℝ) * α).card : ℝ≥0∞) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : q ω j ≤ (s : ℝ) / (k : ℝ) * α
          · have hmem : ω ∈ L s ∩ {ω | q ω j ≤ (s : ℝ) / (k : ℝ) * α} := ⟨hω, hj⟩
            rw [indicator_of_mem hmem, if_pos hj, Nat.cast_one]
          · have hnot : ω ∉ L s ∩ {ω | q ω j ≤ (s : ℝ) / (k : ℝ) * α} := fun h => hj h.2
            rw [indicator_of_notMem hnot, if_neg hj, Nat.cast_zero]
        rw [hsum]
        exact_mod_cast hcard
      · rw [indicator_of_notMem hω]; exact zero_le
    have hint := lintegral_mono (μ := μ) hpt
    rw [lintegral_indicator_const (hL_meas r), mul_comm] at hint
    have hsum_lint : ∀ (S : Finset (Fin m)),
        (∫⁻ ω, ∑ j ∈ S, (L r ∩ {ω | q ω j ≤ (r : ℝ) / (k : ℝ) * α}).indicator
          (fun _ => (1 : ℝ≥0∞)) ω ∂μ) =
        ∑ j ∈ S, μ (L r ∩ {ω | q ω j ≤ (r : ℝ) / (k : ℝ) * α}) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        have hma : Measurable ((L r ∩ {ω | q ω a ≤ (r : ℝ) / (k : ℝ) * α}).indicator
            (fun _ => (1 : ℝ≥0∞))) :=
          measurable_const.indicator ((hL_meas r).inter (measurableSet_le (hq a) measurable_const))
        simp_rw [Finset.sum_insert ha]
        rw [lintegral_add_left hma, lintegral_indicator_const
          ((hL_meas r).inter (measurableSet_le (hq a) measurable_const)), one_mul, ih]
    rw [hsum_lint J] at hint
    exact hint
  -- Step 2: Swap sums over `r` and `j`, then telescope each `j`-sum using PRDS!
  have hswap : ∑ r ∈ Finset.Icc 1 k, μ (L r) ≤
      ∑ j ∈ J, ∑ r ∈ Finset.Icc 1 k,
        μ (L r ∩ {ω | q ω j ≤ (r : ℝ) / (k : ℝ) * α}) / (r : ℝ≥0∞) := by
    calc ∑ r ∈ Finset.Icc 1 k, μ (L r)
        ≤ ∑ r ∈ Finset.Icc 1 k, ∑ j ∈ J,
            μ (L r ∩ {ω | q ω j ≤ (r : ℝ) / (k : ℝ) * α}) / (r : ℝ≥0∞) :=
          Finset.sum_le_sum hlayer
      _ = _ := Finset.sum_comm
  -- Step 3: For each `j ∈ J`, show the telescoping sum is `≤ ENNReal.ofReal (α / k)`.
  have htele : ∀ j ∈ J,
      ∑ r ∈ Finset.Icc 1 k, μ (L r ∩ {ω | q ω j ≤ (r : ℝ) / (k : ℝ) * α}) / (r : ℝ≥0∞) ≤
        ENNReal.ofReal (α / (k : ℝ)) := by
    intro j hj
    -- Define `a r = μ (E r ∩ {q j ≤ (r/k) α}) / r` (with `a (k+1) = 0`)
    -- and `b r = μ (E (r+1) ∩ {q j ≤ (r/k) α}) / r`.
    -- By measure_diff: `μ (L r ∩ Q_r) / r + b r = a r`.
    -- By PRDS on `E (r+1)`: `a (r+1) ≤ b r` for `1 ≤ r < k`, and `a (k+1) = 0 ≤ b k`!
    -- Therefore by induction, `∑_{r=1}^n (μ (L r ∩ Q_r) / r) + a (n+1) ≤ a 1`!
    set Q : ℕ → Set Ω := fun r => {ω | q ω j ≤ (r : ℝ) / (k : ℝ) * α}
    set a : ℕ → ℝ≥0∞ := fun r => if r = 0 then 0 else μ (E r ∩ Q r) / (r : ℝ≥0∞)
    have hstep : ∀ r : ℕ, 1 ≤ r → r ≤ k →
        μ (L r ∩ Q r) / (r : ℝ≥0∞) + a (r + 1) ≤ a r := by
      intro r hr1 hrk
      have hLrQ : (L r ∩ Q r) ∪ (E (r + 1) ∩ Q r) = E r ∩ Q r := by
        ext ω
        simp only [L, mem_union, mem_inter_iff, mem_diff]
        constructor
        · rintro (⟨⟨h1, _⟩, h3⟩ | ⟨h1, h3⟩)
          · exact ⟨h1, h3⟩
          · exact ⟨simesGe_antitone α q J (Nat.le_succ r) h1, h3⟩
        · rintro ⟨h1, h3⟩
          by_cases h2 : ω ∈ E (r + 1)
          · exact Or.inr ⟨h2, h3⟩
          · exact Or.inl ⟨⟨h1, h2⟩, h3⟩
      have hdisjQ : Disjoint (L r ∩ Q r) (E (r + 1) ∩ Q r) :=
        Set.disjoint_left.2 fun _ h1 h2 => h1.1.2 h2.1
      have hmeas2 : MeasurableSet (E (r + 1) ∩ Q r) :=
        (simesGe_measurable hq α J (r + 1)).inter (measurableSet_le (hq j) measurable_const)
      have hsum_eq : μ (L r ∩ Q r) + μ (E (r + 1) ∩ Q r) = μ (E r ∩ Q r) := by
        rw [← measure_union hdisjQ hmeas2, hLrQ]
      have hdiv_eq : μ (L r ∩ Q r) / (r : ℝ≥0∞) + μ (E (r + 1) ∩ Q r) / (r : ℝ≥0∞) = a r := by
        have hr0 : r ≠ 0 := by omega
        simp only [a, hr0, ↓reduceIte, ← ENNReal.add_div, hsum_eq]
      -- Now show `a (r + 1) ≤ μ (E (r + 1) ∩ Q r) / r` using PRDS!
      have hprds_step : a (r + 1) ≤ μ (E (r + 1) ∩ Q r) / (r : ℝ≥0∞) := by
        simp only [a, Nat.succ_ne_zero, ↓reduceIte]
        have hu : 0 < (r : ℝ) / (k : ℝ) * α := by
          have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
          positivity
        have huv : (r : ℝ) / (k : ℝ) * α ≤ ((r + 1 : ℕ) : ℝ) / (k : ℝ) * α := by
          gcongr; exact_mod_cast Nat.le_succ r
        have hp := hprds j hj (E (r + 1)) (simesGe_measurable hq α J (r + 1))
          (simesGe_decreasing α q J (r + 1)) _ _ hu huv
        -- Multiply both sides of `hp` by `ENNReal.ofReal (α / k)`!
        have hfac_pos : 0 < α / (k : ℝ) := div_pos hα hk_rpos
        have h1 : ENNReal.ofReal (((r + 1 : ℕ) : ℝ) / (k : ℝ) * α) =
            ((r + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (α / (k : ℝ)) := by
          rw [← ENNReal.ofReal_natCast (r + 1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
        have h2 : ENNReal.ofReal ((r : ℝ) / (k : ℝ) * α) =
            (r : ℝ≥0∞) * ENNReal.ofReal (α / (k : ℝ)) := by
          rw [← ENNReal.ofReal_natCast r, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; ring
        rw [h1, h2] at hp
        have hmul : μ (E (r + 1) ∩ Q (r + 1)) /
              (((r + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (α / (k : ℝ))) * ENNReal.ofReal (α / (k : ℝ)) ≤
            μ (E (r + 1) ∩ Q r) /
              ((r : ℝ≥0∞) * ENNReal.ofReal (α / (k : ℝ))) * ENNReal.ofReal (α / (k : ℝ)) := by
          gcongr
        have hne0 : ENNReal.ofReal (α / (k : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.2 hfac_pos).ne'
        have hntop : ENNReal.ofReal (α / (k : ℝ)) ≠ ⊤ := ENNReal.ofReal_ne_top
        have hsimp : ∀ (x : ℝ≥0∞) (n : ℕ),
            x / ((n : ℝ≥0∞) * ENNReal.ofReal (α / (k : ℝ))) * ENNReal.ofReal (α / (k : ℝ)) =
            x / (n : ℝ≥0∞) := by
          intro x n
          calc x / ((n : ℝ≥0∞) * ENNReal.ofReal (α / (k : ℝ))) * ENNReal.ofReal (α / (k : ℝ))
              = x * (n : ℝ≥0∞)⁻¹ * ((ENNReal.ofReal (α / (k : ℝ)))⁻¹ * ENNReal.ofReal (α / (k : ℝ))) := by
                rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inr hntop) (Or.inr hne0)]; ring
            _ = x * (n : ℝ≥0∞)⁻¹ * 1 := by rw [ENNReal.inv_mul_cancel hne0 hntop]
            _ = x / (n : ℝ≥0∞) := by rw [mul_one, mul_comm, ← ENNReal.div_eq_inv_mul]
        rw [hsimp _ (r + 1), hsimp _ r] at hmul
        exact hmul
      calc μ (L r ∩ Q r) / (r : ℝ≥0∞) + a (r + 1)
          ≤ μ (L r ∩ Q r) / (r : ℝ≥0∞) + μ (E (r + 1) ∩ Q r) / (r : ℝ≥0∞) := by gcongr
        _ = a r := hdiv_eq
    -- Telescope over `n = 1, ..., k`
    have hind : ∀ n : ℕ, n ≤ k →
        (∑ r ∈ Finset.Icc 1 n, μ (L r ∩ Q r) / (r : ℝ≥0∞)) + a (n + 1) ≤ a 1 := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        by_cases hn0 : n = 0
        · subst hn0
          simpa using hstep 1 le_rfl hn
        · have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
          rw [hIcc, Finset.sum_insert hnotmem]
          calc μ (L (n + 1) ∩ Q (n + 1)) / ((n + 1 : ℕ) : ℝ≥0∞) +
                  (∑ r ∈ Finset.Icc 1 n, μ (L r ∩ Q r) / (r : ℝ≥0∞)) + a (n + 2)
              = (∑ r ∈ Finset.Icc 1 n, μ (L r ∩ Q r) / (r : ℝ≥0∞)) +
                  (μ (L (n + 1) ∩ Q (n + 1)) / ((n + 1 : ℕ) : ℝ≥0∞) + a (n + 2)) := by ac_rfl
            _ ≤ (∑ r ∈ Finset.Icc 1 n, μ (L r ∩ Q r) / (r : ℝ≥0∞)) + a (n + 1) := by
                gcongr; exact hstep (n + 1) (by omega) hn
            _ ≤ a 1 := ih (by omega)
    have hfin := hind k le_rfl
    have ha1 : a 1 ≤ ENNReal.ofReal (α / (k : ℝ)) := by
      simp only [a, one_ne_zero, ↓reduceIte, Nat.cast_one, div_one]
      calc μ (E 1 ∩ Q 1) ≤ μ (Q 1) := measure_mono inter_subset_right
        _ ≤ ENNReal.ofReal ((1 : ℝ) / (k : ℝ) * α) := hsu j hj _
        _ = ENNReal.ofReal (α / (k : ℝ)) := by congr 1; ring
    exact le_trans (le_add_right le_rfl) (le_trans hfin ha1)
  calc ∑ r ∈ Finset.Icc 1 k, μ (L r)
      ≤ ∑ j ∈ J, ∑ r ∈ Finset.Icc 1 k,
          μ (L r ∩ {ω | q ω j ≤ (r : ℝ) / (k : ℝ) * α}) / (r : ℝ≥0∞) := hswap
    _ ≤ ∑ _j ∈ J, ENNReal.ofReal (α / (k : ℝ)) := Finset.sum_le_sum htele
    _ = (k : ℝ≥0∞) * ENNReal.ofReal (α / (k : ℝ)) := by simp [hk_def]
    _ = ENNReal.ofReal α := by
        rw [← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1; field_simp

/-- **Strong FWER control for closed Simes testing under PRDS.**
    If the combined p-values `q` on `Ω₁ × Ω₂` are marginally super-uniform on the true-null set `I₀`
    and satisfy PRDS on `I₀`, then closed testing with Simes local tests controls strong FWER at `α`. -/
theorem adaptive_simes_closed_fwer_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ : Measure (Ω₁ × Ω₂)} [IsProbabilityMeasure μ]
    {q : Ω₁ × Ω₂ → Fin m → ℝ} (hq : ∀ j, Measurable (fun ω => q ω j))
    {I₀ : Finset (Fin m)}
    (hsu : ∀ j ∈ I₀, SuperUniform μ (fun ω => q ω j))
    (hprds : PRDS μ q I₀) {α : ℝ} (hα : 0 < α) :
    μ (ClosedRejectsSome (simesLocal α q) I₀) ≤ ENNReal.ofReal α := by
  by_cases hI₀ : I₀.Nonempty
  · exact le_trans (measure_mono (closedRejectsSome_subset (simesLocal α q) I₀))
      (simes_le hq hI₀ hsu hprds hα)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hI₀]
    have hempty : ClosedRejectsSome (simesLocal α q) ∅ = ∅ := by
      ext ω; simp [ClosedRejectsSome]
    rw [hempty, measure_empty]; exact zero_le

end Simes

end AdaptCert
