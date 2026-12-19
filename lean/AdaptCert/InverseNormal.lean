import Mathlib.Probability.Distributions.Gaussian.Real
import AdaptCert.ConditionalError

/-!
# AdaptCert.InverseNormal

Exact type I error of the inverse-normal (Lehmacher–Wassmer 1999; Cui–Hung–Wang 1999)
combination test on the z-scale, for an arbitrary adaptive stage-2 design.

Setting: `μ₁` is a probability measure on stage-1 data `Ω₁`, `Z₁` is a measurable stage-1
z-statistic, `κ : Kernel Ω₁ Ω₂` is a Markov kernel (the stage-2 data law, which may depend
arbitrarily on `ω₁`), and `Z₂ : Ω₁ → Ω₂ → ℝ` is the stage-2 z-statistic, jointly measurable.

Assumptions (all named, nothing else is assumed):
* `hZ₁ : μ₁.map Z₁ = gaussianReal 0 1` — stage-1 statistic is `N(0,1)` under the null;
* `hZ₂ : ∀ ω₁, (κ ω₁).map (Z₂ ω₁) = gaussianReal 0 1` — the z-scale *p-clud* condition: the
  stage-2 statistic is `N(0,1)` conditionally on stage-1 data, whatever stage-2 design was chosen;
* `hw : w₁ ^ 2 + w₂ ^ 2 = 1` — pre-specified (constant) weights.

Main results:
* `jointLaw_eq_prod`: under `hZ₁, hZ₂`, `(Z₁, Z₂)` has law `N(0,1) ⊗ N(0,1)` under `μ₁ ⊗ₘ κ`
  (a constant conditional law forces independence). Proved, not assumed.
* `invNormal_law`: `w₁ Z₁ + w₂ Z₂ ~ N(0,1)` under `μ₁ ⊗ₘ κ`.
* `invNormal_exact`: the rejection probability `{c ≤ w₁ Z₁ + w₂ Z₂}` equals `N(0,1) [c, ∞)`
  exactly.
* `invNormal_le`: type I error `≤ α` as soon as `N(0,1) [c, ∞) ≤ α`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace AdaptCert

section InverseNormal

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Under a probability measure `μ₁` with `Z₁ ~ N(0,1)` and a Markov kernel `κ` whose
    conditional law of `Z₂ ω₁` is `N(0,1)` for every `ω₁`, the pair `(Z₁, Z₂)` has the product law
    `N(0,1) ⊗ N(0,1)` under `μ₁ ⊗ₘ κ`. -/
theorem jointLaw_eq_prod {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {κ : Kernel Ω₁ Ω₂} [IsMarkovKernel κ]
    {Z₁ : Ω₁ → ℝ} (hZ₁m : Measurable Z₁) (hZ₁ : μ₁.map Z₁ = gaussianReal 0 1)
    {Z₂ : Ω₁ → Ω₂ → ℝ} (hZ₂m : Measurable (fun ω : Ω₁ × Ω₂ => Z₂ ω.1 ω.2))
    (hZ₂ : ∀ ω₁, (κ ω₁).map (Z₂ ω₁) = gaussianReal 0 1) :
    (μ₁ ⊗ₘ κ).map (fun ω : Ω₁ × Ω₂ => (Z₁ ω.1, Z₂ ω.1 ω.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hm : Measurable (fun ω : Ω₁ × Ω₂ => (Z₁ ω.1, Z₂ ω.1 ω.2)) :=
    (hZ₁m.comp measurable_fst).prodMk hZ₂m
  symm
  refine Measure.prod_eq (fun A B hA hB => ?_)
  rw [Measure.map_apply hm (hA.prod hB)]
  have hS : MeasurableSet ((fun ω : Ω₁ × Ω₂ => (Z₁ ω.1, Z₂ ω.1 ω.2)) ⁻¹' (A ×ˢ B)) :=
    hm (hA.prod hB)
  rw [Measure.compProd_apply hS]
  have key : ∀ ω₁, κ ω₁ (Prod.mk ω₁ ⁻¹' ((fun ω : Ω₁ × Ω₂ => (Z₁ ω.1, Z₂ ω.1 ω.2)) ⁻¹' (A ×ˢ B)))
      = (Z₁ ⁻¹' A).indicator (fun _ => gaussianReal 0 1 B) ω₁ := by
    intro ω₁
    have h2 : Measurable (Z₂ ω₁) := hZ₂m.comp measurable_prodMk_left
    by_cases h : Z₁ ω₁ ∈ A
    · have : Prod.mk ω₁ ⁻¹' ((fun ω : Ω₁ × Ω₂ => (Z₁ ω.1, Z₂ ω.1 ω.2)) ⁻¹' (A ×ˢ B))
          = Z₂ ω₁ ⁻¹' B := by
        ext y; simp [h]
      rw [this, ← Measure.map_apply h2 hB, hZ₂, indicator_of_mem (by exact h)]
    · have : Prod.mk ω₁ ⁻¹' ((fun ω : Ω₁ × Ω₂ => (Z₁ ω.1, Z₂ ω.1 ω.2)) ⁻¹' (A ×ˢ B))
          = ∅ := by
        ext y; simp [h]
      rw [this, measure_empty, indicator_of_notMem (by exact h)]
  simp_rw [key]
  rw [lintegral_indicator_const (hZ₁m hA), ← Measure.map_apply hZ₁m hA, hZ₁, mul_comm]

/-- **Inverse-normal combination statistic is exactly `N(0,1)` under adaptation.**
    With pre-specified constant weights `w₁² + w₂² = 1`, `w₁ Z₁ + w₂ Z₂ ~ N(0,1)` under
    `μ₁ ⊗ₘ κ`, for any stage-2 design (kernel `κ`) with `Z₂ ω₁ ~ N(0,1)` given every stage-1
    outcome `ω₁`. Assumed: `hZ₁`, `hZ₂` (z-scale p-clud), `hw`; independence is derived. -/
theorem invNormal_law {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {κ : Kernel Ω₁ Ω₂} [IsMarkovKernel κ]
    {Z₁ : Ω₁ → ℝ} (hZ₁m : Measurable Z₁) (hZ₁ : μ₁.map Z₁ = gaussianReal 0 1)
    {Z₂ : Ω₁ → Ω₂ → ℝ} (hZ₂m : Measurable (fun ω : Ω₁ × Ω₂ => Z₂ ω.1 ω.2))
    (hZ₂ : ∀ ω₁, (κ ω₁).map (Z₂ ω₁) = gaussianReal 0 1)
    {w₁ w₂ : ℝ} (hw : w₁ ^ 2 + w₂ ^ 2 = 1) :
    (μ₁ ⊗ₘ κ).map (fun ω : Ω₁ × Ω₂ => w₁ * Z₁ ω.1 + w₂ * Z₂ ω.1 ω.2) = gaussianReal 0 1 := by
  have hpair := jointLaw_eq_prod hZ₁m hZ₁ hZ₂m hZ₂
  have hm : Measurable (fun ω : Ω₁ × Ω₂ => (Z₁ ω.1, Z₂ ω.1 ω.2)) :=
    (hZ₁m.comp measurable_fst).prodMk hZ₂m
  have hcomp : (fun ω : Ω₁ × Ω₂ => w₁ * Z₁ ω.1 + w₂ * Z₂ ω.1 ω.2) =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ (Prod.map (w₁ * ·) (w₂ * ·)) ∘
        (fun ω : Ω₁ × Ω₂ => (Z₁ ω.1, Z₂ ω.1 ω.2)) := by
    ext ω; simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) hm, hpair,
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_mul]
  have := gaussianReal_conv_gaussianReal (m₁ := w₁ * 0) (m₂ := w₂ * 0)
    (v₁ := NNReal.mk (w₁ ^ 2) (sq_nonneg _) * 1) (v₂ := NNReal.mk (w₂ ^ 2) (sq_nonneg _) * 1)
  rw [Measure.conv] at this
  rw [this]
  congr 1
  · simp
  · ext; simp [hw]

/-- **Exact type I error of the inverse-normal test under arbitrary stage-2 adaptation.**
    The probability of the rejection event `c ≤ w₁ Z₁ + w₂ Z₂` equals `N(0,1) [c, ∞)`. -/
theorem invNormal_exact {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {κ : Kernel Ω₁ Ω₂} [IsMarkovKernel κ]
    {Z₁ : Ω₁ → ℝ} (hZ₁m : Measurable Z₁) (hZ₁ : μ₁.map Z₁ = gaussianReal 0 1)
    {Z₂ : Ω₁ → Ω₂ → ℝ} (hZ₂m : Measurable (fun ω : Ω₁ × Ω₂ => Z₂ ω.1 ω.2))
    (hZ₂ : ∀ ω₁, (κ ω₁).map (Z₂ ω₁) = gaussianReal 0 1)
    {w₁ w₂ : ℝ} (hw : w₁ ^ 2 + w₂ ^ 2 = 1) (c : ℝ) :
    (μ₁ ⊗ₘ κ) {ω : Ω₁ × Ω₂ | c ≤ w₁ * Z₁ ω.1 + w₂ * Z₂ ω.1 ω.2} =
      gaussianReal 0 1 (Ici c) := by
  have hm : Measurable (fun ω : Ω₁ × Ω₂ => w₁ * Z₁ ω.1 + w₂ * Z₂ ω.1 ω.2) :=
    ((hZ₁m.comp measurable_fst).const_mul w₁).add (hZ₂m.const_mul w₂)
  rw [← invNormal_law hZ₁m hZ₁ hZ₂m hZ₂ hw, Measure.map_apply hm measurableSet_Ici]
  rfl

/-- **Type I error control of the inverse-normal test.** If the critical value `c` satisfies
    `N(0,1) [c, ∞) ≤ α` (e.g. `c = z_{1-α}`), then for every adaptive stage-2 design satisfying the
    z-scale p-clud condition, the rejection probability is at most `α`. -/
theorem invNormal_le {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {κ : Kernel Ω₁ Ω₂} [IsMarkovKernel κ]
    {Z₁ : Ω₁ → ℝ} (hZ₁m : Measurable Z₁) (hZ₁ : μ₁.map Z₁ = gaussianReal 0 1)
    {Z₂ : Ω₁ → Ω₂ → ℝ} (hZ₂m : Measurable (fun ω : Ω₁ × Ω₂ => Z₂ ω.1 ω.2))
    (hZ₂ : ∀ ω₁, (κ ω₁).map (Z₂ ω₁) = gaussianReal 0 1)
    {w₁ w₂ : ℝ} (hw : w₁ ^ 2 + w₂ ^ 2 = 1) {c α : ℝ}
    (hc : gaussianReal 0 1 (Ici c) ≤ ENNReal.ofReal α) :
    (μ₁ ⊗ₘ κ) {ω : Ω₁ × Ω₂ | c ≤ w₁ * Z₁ ω.1 + w₂ * Z₂ ω.1 ω.2} ≤ ENNReal.ofReal α := by
  rw [invNormal_exact hZ₁m hZ₁ hZ₂m hZ₂ hw c]
  exact hc

end InverseNormal

end AdaptCert
