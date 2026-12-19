import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# AdaptCert.ConditionalError

Formalization of two-stage adaptive clinical trial designs via Markov kernels:

* `CondSuperUniform κ p₂`: the stage-2 p-value `p₂ ω₁ ω₂` is conditionally super-uniform given
  stage-1 data `ω₁` (the *p-clud* condition of Brannath, Posch & Bauer 2002), allowing arbitrary
  `ω₁`-dependent stage-2 adaptations (sample-size re-estimation, arm selection, enrichment).
* `condError_le`: **Müller–Schäfer Conditional Error Principle** (2004). If a pre-planned
  conditional error function `A : Ω₁ → ℝ≥0∞` satisfies `∫⁻ ω₁, A ω₁ ∂μ₁ ≤ α` and an adapted
  stage-2 rejection region `R` satisfies `κ ω₁ (Prod.mk ω₁ ⁻¹' R) ≤ A ω₁` a.e., then the
  unconditional type I error `(μ₁ ⊗ₘ κ) R` is at most `α`.
* `combTest_le`: **Combination-test soundness** (Bauer & Köhne 1994; Cui, Hung & Wang 1999;
  Lehmacher & Wassmer 1999). Any threshold-defined stage-2 rejection rule `p₂ ω₁ ω₂ ≤ τ ω₁`
  under `CondSuperUniform κ p₂` with `∫⁻ ω₁, ENNReal.ofReal (τ ω₁) ∂μ₁ ≤ α` controls
  unconditional type I error at `α`.
* `naive_retest_inflates`: **Constructive counterexample**. A naive two-stage peek-and-retest
  rule (reject if `p₁ ≤ α`, otherwise re-test stage 2 at level `α`) has exact unconditional
  type I error `2α - α² > α` for every `0 < α < 1`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AdaptCert

section TwoStage

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- The stage-2 p-value `p₂ ω₁ ω₂` is conditionally super-uniform given stage-1 data `ω₁`
    (the *p-clud* condition): for every stage-1 outcome `ω₁` and every threshold `u`,
    `κ ω₁ {ω₂ | p₂ ω₁ ω₂ ≤ u} ≤ u`. -/
def CondSuperUniform (κ : Kernel Ω₁ Ω₂) (p₂ : Ω₁ → Ω₂ → ℝ) : Prop :=
  ∀ (ω₁ : Ω₁) (u : ℝ), κ ω₁ {ω₂ | p₂ ω₁ ω₂ ≤ u} ≤ ENNReal.ofReal u

/-- **Müller–Schäfer Conditional Error Principle (2004).**
    Under a two-stage adaptive law `μ₁ ⊗ₘ κ` (where `κ` may depend arbitrarily on stage-1 data
    `ω₁`, e.g., unblinded sample-size re-estimation or design modification), any measurable
    rejection region `R` whose conditional type I error given `ω₁` is bounded a.e. by a
    conditional error function `A` with `∫⁻ A ∂μ₁ ≤ α` controls unconditional type I error at `α`. -/
theorem condError_le {μ₁ : Measure Ω₁} [SFinite μ₁] {κ : Kernel Ω₁ Ω₂} [IsSFiniteKernel κ]
    {A : Ω₁ → ℝ≥0∞} {R : Set (Ω₁ × Ω₂)} {α : ℝ}
    (hR : MeasurableSet R)
    (hcond : ∀ᵐ ω₁ ∂μ₁, κ ω₁ (Prod.mk ω₁ ⁻¹' R) ≤ A ω₁)
    (hA : ∫⁻ ω₁, A ω₁ ∂μ₁ ≤ ENNReal.ofReal α) :
    (μ₁ ⊗ₘ κ) R ≤ ENNReal.ofReal α := by
  rw [Measure.compProd_apply hR]
  exact (lintegral_mono_ae hcond).trans hA

/-- **Combination-test soundness.**
    Any two-stage combination test expressed as a stage-1-determined stage-2 rejection threshold
    `τ : Ω₁ → ℝ` (covering Fisher's product test `τ ω₁ = min 1 (c_α / p₁ ω₁)` (without truncation
    `∫⁻ ofReal (c_α / p₁)` diverges, so `hτ` fails), and the inverse-normal /
    Cui–Hung–Wang test `τ ω₁ = 1 - Φ((z_{1-α} - w₁ Φ⁻¹(1 - p₁ ω₁)) / w₂)` with pre-specified
    weights) controls unconditional type I error at `α` whenever `p₂` is conditionally
    super-uniform (`CondSuperUniform κ p₂`) and `∫⁻ ω₁, ENNReal.ofReal (τ ω₁) ∂μ₁ ≤ α`. -/
theorem combTest_le {μ₁ : Measure Ω₁} [SFinite μ₁] {κ : Kernel Ω₁ Ω₂} [IsSFiniteKernel κ]
    {p₂ : Ω₁ → Ω₂ → ℝ} {τ : Ω₁ → ℝ} {α : ℝ}
    (hp₂ : CondSuperUniform κ p₂)
    (hR : MeasurableSet {ω : Ω₁ × Ω₂ | p₂ ω.1 ω.2 ≤ τ ω.1})
    (hτ : ∫⁻ ω₁, ENNReal.ofReal (τ ω₁) ∂μ₁ ≤ ENNReal.ofReal α) :
    (μ₁ ⊗ₘ κ) {ω : Ω₁ × Ω₂ | p₂ ω.1 ω.2 ≤ τ ω.1} ≤ ENNReal.ofReal α := by
  refine condError_le hR ?_ hτ
  exact Filter.Eventually.of_forall fun ω₁ => hp₂ ω₁ (τ ω₁)

end TwoStage

/-! ### Constructive counterexample: naive two-stage peek-and-retest inflates type I error -/

section Counterexample

/-- Uniform distribution on `[0, 1]` as a measure on `ℝ`. -/
noncomputable abbrev unif01 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

/-- Naive two-stage peek-and-retest rejection event on independent `U[0, 1]` stage p-values
    `(p₁, p₂)`: reject if `p₁ ≤ α`, otherwise continue and reject if `p₂ ≤ α`. -/
def naiveRetest (α : ℝ) : Set (ℝ × ℝ) :=
  {ω | ω.1 ≤ α ∨ ω.2 ≤ α}

/-- Exact type I error of `naiveRetest α` under independent `U[0, 1]` p-values is `2α - α²`. -/
theorem naive_retest_prob {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    (unif01.prod unif01) (naiveRetest α) = ENNReal.ofReal (2 * α - α ^ 2) := by
  have hdisj : naiveRetest α = (Iic α ×ˢ (univ : Set ℝ)) ∪ (Ioi α ×ˢ Iic α) := by
    ext ⟨x, y⟩
    simp only [naiveRetest, mem_union, mem_prod, mem_Iic, mem_univ, and_true, mem_Ioi]
    change x ≤ α ∨ y ≤ α ↔ x ≤ α ∨ α < x ∧ y ≤ α
    constructor
    · rintro (hx | hy)
      · exact Or.inl hx
      · by_cases h : x ≤ α
        · exact Or.inl h
        · exact Or.inr ⟨lt_of_not_ge h, hy⟩
    · rintro (hx | ⟨_, hy⟩)
      · exact Or.inl hx
      · exact Or.inr hy
  have hdj : Disjoint (Iic α ×ˢ (univ : Set ℝ)) (Ioi α ×ˢ Iic α) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨hx, _⟩ ⟨hx', _⟩
    simp only [mem_Iic, mem_Ioi] at hx hx'
    exact not_lt_of_ge hx hx'
  have hm2 : MeasurableSet (Ioi α ×ˢ Iic α) := measurableSet_Ioi.prod measurableSet_Iic
  rw [hdisj, measure_union hdj hm2, Measure.prod_prod, Measure.prod_prod]
  have hIcc : unif01 univ = 1 := by
    simp [unif01, Real.volume_Icc]
  have hIic : unif01 (Iic α) = ENNReal.ofReal α := by
    simp only [unif01, Measure.restrict_apply measurableSet_Iic]
    have hset : Iic α ∩ Icc (0 : ℝ) 1 = Icc 0 α := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1', h2', _⟩ => ⟨h2', h1'⟩, fun ⟨h2', h1'⟩ => ⟨h1', h2', h1'.trans h1⟩⟩
    rw [hset, Real.volume_Icc, sub_zero]
  have hIoi : unif01 (Ioi α) = ENNReal.ofReal (1 - α) := by
    simp only [unif01, Measure.restrict_apply measurableSet_Ioi]
    have hset : Ioi α ∩ Icc (0 : ℝ) 1 = Ioc α 1 := by
      ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
      exact ⟨fun ⟨h1', _, h3'⟩ => ⟨h1', h3'⟩, fun ⟨h1', h3'⟩ => ⟨h1', h0.trans h1'.le, h3'⟩⟩
    rw [hset, Real.volume_Ioc]
  rw [hIic, hIcc, hIoi, mul_one, ← ENNReal.ofReal_mul (sub_nonneg.mpr h1),
    ← ENNReal.ofReal_add h0 (mul_nonneg (sub_nonneg.mpr h1) h0)]
  congr 1
  ring

/-- For every `0 < α < 1`, naive two-stage peek-and-retest strictly inflates type I error. -/
theorem naive_retest_inflates {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ENNReal.ofReal α < (unif01.prod unif01) (naiveRetest α) := by
  rw [naive_retest_prob h0.le h1.le]
  apply ENNReal.ofReal_lt_ofReal_iff (by nlinarith) |>.mpr
  nlinarith

end Counterexample

end AdaptCert
