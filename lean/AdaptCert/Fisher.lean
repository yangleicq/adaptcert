import AdaptCert.ConditionalError
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# AdaptCert.Fisher

The **Bauer–Köhne (1994) two-stage Fisher product test with early stopping**, with its type I
error bound proved from scratch (no assumed integral identity).

Design: stage 1 yields `p₁`. If `p₁ ≤ α₁` stop and reject (early efficacy); if `p₁ ≥ α₀` stop
for futility (no rejection); otherwise continue to stage 2 and reject iff the Fisher product
satisfies `p₁ * p₂ ≤ c`.

* `bkReject α₁ α₀ c p₁ p₂`: the rejection region in `Ω₁ × Ω₂`.
* `bk_section_le`: conditional error function. For `p₁ ω₁ > 0`,
  `κ ω₁ {ω₂ | p₁ ω₁ * p₂ ω₁ ω₂ ≤ c} ≤ ofReal (c / p₁ ω₁)`.
* `bauerKoehne_le`: `(μ₁ ⊗ₘ κ) bkReject ≤ ofReal (α₁ + c * (log α₀ - log α₁))`.
* `bauerKoehne_level`: if `α₁ + c * (log α₀ - log α₁) ≤ α` then the type I error is `≤ ofReal α`.

**Assumptions (all explicit hypotheses).**
* `hp₁ : Measurable p₁` and `hmap : μ₁.map p₁ = unif01`: the stage-1 p-value is exactly uniform
  under the null (the only distributional assumption on stage 1).
* `[IsMarkovKernel κ]`: stage 2 is a probability kernel given stage-1 data.
* `hp₂ : CondSuperUniform κ p₂`: the stage-2 p-value is conditionally super-uniform given
  stage-1 data (p-clud), so arbitrary stage-2 adaptation depending on `ω₁` is allowed.
* `hp₂m : Measurable (fun ω : Ω₁ × Ω₂ => p₂ ω.1 ω.2)`: joint measurability.
* Constants `0 < c ≤ α₁ < α₀ ≤ 1`. The condition `c ≤ α₁` makes `c / p₁ < 1` on the
  continuation region `α₁ < p₁ < α₀`, so no truncation `min 1 (c / p₁)` is needed.

The bound `α₁ + c (log α₀ - log α₁)` is exactly the level that Bauer and Köhne calibrate; it is
attained with equality when `p₂` is exactly uniform and independent of `p₁` (equality is not
proved here, only the upper bound, which is what type I error control needs).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AdaptCert

section BauerKoehne

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]

/-- Rejection region of the Bauer–Köhne two-stage Fisher product test with early stopping:
    reject at stage 1 if `p₁ ≤ α₁`; continue if `α₁ < p₁ < α₀` and reject if `p₁ * p₂ ≤ c`;
    stop for futility (accept) if `p₁ ≥ α₀`. -/
def bkReject (α₁ α₀ c : ℝ) (p₁ : Ω₁ → ℝ) (p₂ : Ω₁ → Ω₂ → ℝ) : Set (Ω₁ × Ω₂) :=
  {ω | p₁ ω.1 ≤ α₁ ∨ (α₁ < p₁ ω.1 ∧ p₁ ω.1 < α₀ ∧ p₁ ω.1 * p₂ ω.1 ω.2 ≤ c)}

/-- The Bauer–Köhne rejection region is measurable when `p₁` and `p₂` are. -/
theorem measurableSet_bkReject {α₁ α₀ c : ℝ} {p₁ : Ω₁ → ℝ} {p₂ : Ω₁ → Ω₂ → ℝ}
    (hp₁ : Measurable p₁) (hp₂m : Measurable (fun ω : Ω₁ × Ω₂ => p₂ ω.1 ω.2)) :
    MeasurableSet (bkReject α₁ α₀ c p₁ p₂) := by
  have h1 : Measurable (fun ω : Ω₁ × Ω₂ => p₁ ω.1) := hp₁.comp measurable_fst
  have e1 : MeasurableSet {ω : Ω₁ × Ω₂ | p₁ ω.1 ≤ α₁} := measurableSet_le h1 measurable_const
  have e2 : MeasurableSet {ω : Ω₁ × Ω₂ | α₁ < p₁ ω.1} := measurableSet_lt measurable_const h1
  have e3 : MeasurableSet {ω : Ω₁ × Ω₂ | p₁ ω.1 < α₀} := measurableSet_lt h1 measurable_const
  have e4 : MeasurableSet {ω : Ω₁ × Ω₂ | p₁ ω.1 * p₂ ω.1 ω.2 ≤ c} :=
    measurableSet_le (h1.mul hp₂m) measurable_const
  exact e1.union (e2.inter (e3.inter e4))

/-- **Conditional error function of the Fisher product test.** If `p₁ ω₁ > 0` and `p₂` is
    conditionally super-uniform, the stage-2 rejection probability of `p₁ ω₁ * p₂ ω₁ · ≤ c`
    is at most `ofReal (c / p₁ ω₁)`, since `p₁ p₂ ≤ c ↔ p₂ ≤ c / p₁`. -/
theorem bk_section_le {κ : Kernel Ω₁ Ω₂} {p₁ : Ω₁ → ℝ} {p₂ : Ω₁ → Ω₂ → ℝ} {c : ℝ}
    (hp₂ : CondSuperUniform κ p₂) {ω₁ : Ω₁} (h : 0 < p₁ ω₁) :
    κ ω₁ {ω₂ | p₁ ω₁ * p₂ ω₁ ω₂ ≤ c} ≤ ENNReal.ofReal (c / p₁ ω₁) := by
  have hset : {ω₂ | p₁ ω₁ * p₂ ω₁ ω₂ ≤ c} = {ω₂ | p₂ ω₁ ω₂ ≤ c / p₁ ω₁} := by
    ext ω₂
    simp only [mem_ofPred_eq]
    rw [le_div_iff₀ h, mul_comm]
  rw [hset]
  exact hp₂ ω₁ _

/-- Pushforward of the stage-1 level function: the conditional error function as a function of
    the stage-1 p-value. -/
private noncomputable def bkG (α₁ α₀ c : ℝ) (x : ℝ) : ℝ≥0∞ :=
  (Iic α₁).indicator (fun _ => (1 : ℝ≥0∞)) x +
    (Ioo α₁ α₀).indicator (fun x => ENNReal.ofReal (c / x)) x

private lemma measurable_bkG (α₁ α₀ c : ℝ) : Measurable (bkG α₁ α₀ c) := by
  unfold bkG
  refine Measurable.add (measurable_const.indicator measurableSet_Iic) ?_
  refine Measurable.indicator ?_ measurableSet_Ioo
  exact ENNReal.measurable_ofReal.comp (measurable_const.div measurable_id)

private lemma lintegral_bkG {α₁ α₀ c : ℝ} (hc : 0 < c) (hcα : c ≤ α₁) (h10 : α₁ < α₀)
    (h01 : α₀ ≤ 1) :
    ∫⁻ x, bkG α₁ α₀ c x ∂unif01 =
      ENNReal.ofReal (α₁ + c * (Real.log α₀ - Real.log α₁)) := by
  have hα₁ : 0 < α₁ := hc.trans_le hcα
  have hlog : 0 ≤ Real.log α₀ - Real.log α₁ :=
    sub_nonneg.mpr (Real.log_le_log hα₁ h10.le)
  -- first term
  have hfirst : ∫⁻ x, (Iic α₁).indicator (fun _ => (1 : ℝ≥0∞)) x ∂unif01 = ENNReal.ofReal α₁ := by
    rw [lintegral_indicator_const measurableSet_Iic, one_mul]
    simp only [unif01, Measure.restrict_apply measurableSet_Iic]
    have hset : Iic α₁ ∩ Icc (0 : ℝ) 1 = Icc 0 α₁ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1', h2', _⟩ => ⟨h2', h1'⟩,
        fun ⟨h2', h1'⟩ => ⟨h1', h2', h1'.trans (h10.le.trans h01)⟩⟩
    rw [hset, Real.volume_Icc, sub_zero]
  -- second term
  have hsecond : ∫⁻ x, (Ioo α₁ α₀).indicator (fun x => ENNReal.ofReal (c / x)) x ∂unif01 =
      ENNReal.ofReal (c * (Real.log α₀ - Real.log α₁)) := by
    rw [lintegral_indicator measurableSet_Ioo]
    simp only [unif01, Measure.restrict_restrict measurableSet_Ioo]
    have hset : Ioo α₁ α₀ ∩ Icc (0 : ℝ) 1 = Ioo α₁ α₀ := by
      ext x; simp only [mem_inter_iff, mem_Ioo, mem_Icc]
      exact ⟨fun h => h.1, fun h =>
        ⟨h, hα₁.trans h.1 |>.le, h.2.le.trans h01⟩⟩
    rw [hset]
    have hinv : IntervalIntegrable (fun x : ℝ => x⁻¹) volume α₁ α₀ :=
      intervalIntegral.intervalIntegrable_inv
        (fun x hx => by
          rw [uIcc_of_le h10.le] at hx
          exact (hα₁.trans_le hx.1).ne') continuousOn_id
    have hint : Integrable (fun x : ℝ => c / x) (volume.restrict (Ioo α₁ α₀)) := by
      have h1 : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo α₁ α₀) volume :=
        (hinv.1).mono_set Ioo_subset_Ioc_self
      simpa [div_eq_mul_inv] using h1.const_mul c
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo α₁ α₀)] fun x : ℝ => c / x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact div_nonneg hc.le (hα₁.trans hx.1).le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
    congr 1
    have h0 : (0 : ℝ) ∉ uIcc α₁ α₀ := by
      rw [uIcc_of_le h10.le]
      intro h; exact absurd h.1 (not_le.mpr hα₁)
    have : ∫ x in Ioo α₁ α₀, c / x = c * Real.log (α₀ / α₁) := by
      calc ∫ x in Ioo α₁ α₀, c / x = ∫ x in Ioo α₁ α₀, c * x⁻¹ := by simp only [div_eq_mul_inv]
        _ = c * Real.log (α₀ / α₁) := by
          rw [← integral_Ioc_eq_integral_Ioo, integral_const_mul,
            ← intervalIntegral.integral_of_le h10.le, integral_inv h0]
    rw [this, Real.log_div (hα₁.trans h10).ne' hα₁.ne']
  unfold bkG
  rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic), hfirst, hsecond,
    ← ENNReal.ofReal_add hα₁.le (mul_nonneg hc.le hlog)]

/-- **Bauer–Köhne (1994) type I error bound.** Let `p₁` be exactly uniform under the null
    (`μ₁.map p₁ = unif01`), `κ` a Markov kernel and `p₂` conditionally super-uniform
    (p-clud, `CondSuperUniform κ p₂`) and jointly measurable. For `0 < c ≤ α₁ < α₀ ≤ 1`, the
    two-stage Fisher product test with early efficacy stop at `α₁`, futility stop at `α₀`, and
    Fisher rule `p₁ p₂ ≤ c` on the continuation region has type I error at most
    `α₁ + c (log α₀ - log α₁)`. This is the level Bauer and Köhne calibrate (attained when `p₂`
    is exactly uniform; only the upper bound is proved here). `c ≤ α₁` ensures `c / p₁ < 1` on
    the continuation region, so no truncation is needed. -/
theorem bauerKoehne_le {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {κ : Kernel Ω₁ Ω₂} [IsMarkovKernel κ]
    {p₁ : Ω₁ → ℝ} {p₂ : Ω₁ → Ω₂ → ℝ} {α₁ α₀ c : ℝ}
    (hp₁ : Measurable p₁) (hmap : μ₁.map p₁ = unif01)
    (hp₂ : CondSuperUniform κ p₂) (hp₂m : Measurable (fun ω : Ω₁ × Ω₂ => p₂ ω.1 ω.2))
    (hc : 0 < c) (hcα : c ≤ α₁) (h10 : α₁ < α₀) (h01 : α₀ ≤ 1) :
    (μ₁ ⊗ₘ κ) (bkReject α₁ α₀ c p₁ p₂) ≤
      ENNReal.ofReal (α₁ + c * (Real.log α₀ - Real.log α₁)) := by
  have hA : ∫⁻ ω₁, bkG α₁ α₀ c (p₁ ω₁) ∂μ₁ ≤
      ENNReal.ofReal (α₁ + c * (Real.log α₀ - Real.log α₁)) := by
    rw [← lintegral_map (measurable_bkG α₁ α₀ c) hp₁, hmap, lintegral_bkG hc hcα h10 h01]
  refine condError_le (A := fun ω₁ => bkG α₁ α₀ c (p₁ ω₁))
    (measurableSet_bkReject hp₁ hp₂m) (Filter.Eventually.of_forall fun ω₁ => ?_) hA
  have hα₁ : 0 < α₁ := hc.trans_le hcα
  by_cases h1 : p₁ ω₁ ≤ α₁
  · have hG : bkG α₁ α₀ c (p₁ ω₁) = 1 := by
      have hnot : p₁ ω₁ ∉ Ioo α₁ α₀ := fun h => absurd h.1 (not_lt.mpr h1)
      simp [bkG, h1, hnot]
    rw [hG]
    exact prob_le_one
  · push Not at h1
    by_cases h2 : p₁ ω₁ < α₀
    · have hG : bkG α₁ α₀ c (p₁ ω₁) = ENNReal.ofReal (c / p₁ ω₁) := by
        have hn : p₁ ω₁ ∉ Iic α₁ := fun h => absurd h (not_le.mpr h1)
        simp [bkG, hn, h1, h2]
      rw [hG]
      refine le_trans (measure_mono ?_) (bk_section_le hp₂ (hα₁.trans h1) (c := c))
      intro ω₂ hω₂
      simp only [bkReject, mem_preimage, mem_ofPred_eq] at hω₂ ⊢
      rcases hω₂ with h | ⟨_, _, h⟩
      · exact absurd h (not_le.mpr h1)
      · exact h
    · push Not at h2
      have : Prod.mk ω₁ ⁻¹' bkReject α₁ α₀ c p₁ p₂ = ∅ := by
        ext ω₂
        simp only [bkReject, mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro (h | ⟨_, h, _⟩)
        · exact absurd h (not_le.mpr h1)
        · exact absurd h (not_lt.mpr h2)
      rw [this, measure_empty]
      exact bot_le

/-- **Level-`α` form of the Bauer–Köhne bound.** If the calibrated level
    `α₁ + c (log α₀ - log α₁)` is at most `α`, the two-stage Fisher product test with early
    stopping controls the type I error at `α`, under the same assumptions as `bauerKoehne_le`. -/
theorem bauerKoehne_level {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁] {κ : Kernel Ω₁ Ω₂}
    [IsMarkovKernel κ] {p₁ : Ω₁ → ℝ} {p₂ : Ω₁ → Ω₂ → ℝ} {α₁ α₀ c α : ℝ}
    (hp₁ : Measurable p₁) (hmap : μ₁.map p₁ = unif01)
    (hp₂ : CondSuperUniform κ p₂) (hp₂m : Measurable (fun ω : Ω₁ × Ω₂ => p₂ ω.1 ω.2))
    (hc : 0 < c) (hcα : c ≤ α₁) (h10 : α₁ < α₀) (h01 : α₀ ≤ 1)
    (hlevel : α₁ + c * (Real.log α₀ - Real.log α₁) ≤ α) :
    (μ₁ ⊗ₘ κ) (bkReject α₁ α₀ c p₁ p₂) ≤ ENNReal.ofReal α :=
  (bauerKoehne_le hp₁ hmap hp₂ hp₂m hc hcα h10 h01).trans (ENNReal.ofReal_le_ofReal hlevel)

end BauerKoehne

end AdaptCert
