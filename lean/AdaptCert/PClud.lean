import AdaptCert.ConditionalError
import AdaptCert.Soundness

/-!
# AdaptCert.PClud

Deriving the *p-clud* premise (`CondSuperUniform`) from an explicit information-flow model,
instead of assuming it, and a counterexample when the information flow is violated.

## Model
* a measurable design space `D`;
* an interim adaptation rule `d : Ω₁ → D` (measurable, otherwise **arbitrary**: it may depend on
  the stage-1 data in any way, e.g. re-estimated sample size, selected arm);
* a stage-2 data law per design `ν : Kernel D Ω₂`, which does **not** see `ω₁` (stage-2 data come
  from new patients, so the law depends on stage-1 data only through the chosen design);
* a pre-specified stage-2 test per design `q : D → Ω₂ → ℝ`, valid under each design:
  `hq : ∀ δ, SuperUniform (ν δ) (q δ)`.

The realised stage-2 kernel is `ν.comap d hd : Kernel Ω₁ Ω₂`, `ω₁ ↦ ν (d ω₁)`.

## Main results
* `condSuperUniform_of_design`: `CondSuperUniform (ν.comap d hd) (fun ω₁ ω₂ => q (d ω₁) ω₂)`.
  Assumes only per-design validity `hq` (and measurability of `d`); the structural fact that
  `ν` does not see `ω₁` is built into the *type* of `ν`.
* `adaptive_design_combTest_le`: end-to-end type I error control of the threshold test
  `q (d ω₁) ω₂ ≤ τ ω₁` under `μ₁ ⊗ₘ ν.comap d hd`. Assumes `hq`, s-finiteness of `μ₁` and `ν`,
  measurability of the rejection set, and the budget `∫⁻ ofReal (τ ω₁) ∂μ₁ ≤ ofReal α`.
* `pipeline_inflates`: counterexample when the information flow is violated (stage-2 p-value
  reuses stage-1 data, "pipeline"/overlapping patients): `¬ CondSuperUniform κ p₂`, while the
  budget hypothesis holds with equality, and the type I error is `ofReal (2α) > ofReal α`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AdaptCert

section Design

variable {Ω₁ Ω₂ D : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace D]

/-- **p-clud derived from the design model.** If the stage-2 test `q δ` is valid under the stage-2
    law `ν δ` for every design `δ`, then for any measurable (otherwise arbitrary) adaptation
    rule `d : Ω₁ → D`, the adapted p-value `q (d ω₁) ω₂` is conditionally super-uniform given
    stage-1 data under the adapted kernel `ν.comap d hd`. -/
theorem condSuperUniform_of_design (ν : Kernel D Ω₂) (d : Ω₁ → D) (hd : Measurable d)
    (q : D → Ω₂ → ℝ) (hq : ∀ δ, SuperUniform (ν δ) (q δ)) :
    CondSuperUniform (ν.comap d hd) (fun ω₁ ω₂ => q (d ω₁) ω₂) := by
  intro ω₁ u
  rw [Kernel.comap_apply]
  exact hq (d ω₁) u

/-- **End-to-end adaptive design soundness.** With stage-2 law `ν` not seeing `ω₁`, pre-specified
    per-design valid tests `q`, an arbitrary measurable interim adaptation `d`, and a
    stage-1-determined threshold `τ` with `∫⁻ ofReal (τ ω₁) ∂μ₁ ≤ ofReal α`, the unconditional
    type I error of `q (d ω₁) ω₂ ≤ τ ω₁` under `μ₁ ⊗ₘ ν.comap d hd` is at most `α`.
    Assumed: `hq` (per-design validity), s-finiteness, measurability of the rejection set `hR`,
    and the budget `hτ`. -/
theorem adaptive_design_combTest_le {μ₁ : Measure Ω₁} [SFinite μ₁]
    (ν : Kernel D Ω₂) [IsSFiniteKernel ν] (d : Ω₁ → D) (hd : Measurable d)
    (q : D → Ω₂ → ℝ) (hq : ∀ δ, SuperUniform (ν δ) (q δ)) {τ : Ω₁ → ℝ} {α : ℝ}
    (hR : MeasurableSet {ω : Ω₁ × Ω₂ | q (d ω.1) ω.2 ≤ τ ω.1})
    (hτ : ∫⁻ ω₁, ENNReal.ofReal (τ ω₁) ∂μ₁ ≤ ENNReal.ofReal α) :
    (μ₁ ⊗ₘ ν.comap d hd) {ω : Ω₁ × Ω₂ | q (d ω.1) ω.2 ≤ τ ω.1} ≤ ENNReal.ofReal α :=
  combTest_le (condSuperUniform_of_design ν d hd q hq) hR hτ

end Design

/-! ### Counterexample: stage-2 p-value reuses stage-1 information -/

section Pipeline

/-- Stage-2 p-value that completely reuses stage-1 data (extreme "pipeline"/overlap). -/
def pipelineP₂ (ω₁ _ω₂ : ℝ) : ℝ := ω₁

/-- Stage-1-determined threshold: spend `2α` on the half `ω₁ ≤ 1/2`, nothing elsewhere. -/
noncomputable def pipelineτ (α : ℝ) (ω₁ : ℝ) : ℝ := if ω₁ ≤ 1 / 2 then 2 * α else 0

/-- Stage-2 kernel that ignores `ω₁`: fresh uniform stage-2 data. -/
noncomputable def pipelineκ : Kernel ℝ ℝ := Kernel.const ℝ unif01

private theorem unif01_Iic {a : ℝ} (h1 : a ≤ 1) :
    unif01 (Iic a) = ENNReal.ofReal a := by
  simp only [unif01, Measure.restrict_apply measurableSet_Iic]
  have hset : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1', h2', _⟩ => ⟨h2', h1'⟩, fun ⟨h2', h1'⟩ => ⟨h1', h2', h1'.trans h1⟩⟩
  rw [hset, Real.volume_Icc, sub_zero]

/-- The CEP budget holds with equality: `∫⁻ ofReal (τ) ∂unif01 = ofReal α` for `0 ≤ α`. -/
theorem pipeline_budget {α : ℝ} (h0 : 0 ≤ α) :
    ∫⁻ ω₁, ENNReal.ofReal (pipelineτ α ω₁) ∂unif01 = ENNReal.ofReal α := by
  have hfun : (fun ω₁ : ℝ => ENNReal.ofReal (pipelineτ α ω₁)) =
      (Iic (1 / 2 : ℝ)).indicator (fun _ => ENNReal.ofReal (2 * α)) := by
    funext x
    by_cases hx : x ≤ 1 / 2
    · rw [pipelineτ]; simp only [hx, ↓reduceIte]; rw [indicator_of_mem (mem_Iic.2 hx)]
    · rw [pipelineτ]; simp only [hx, ↓reduceIte]; rw [indicator_of_notMem (by simpa using hx)]
      simp
  rw [hfun, lintegral_indicator_const measurableSet_Iic, unif01_Iic (by norm_num),
    ← ENNReal.ofReal_mul (mul_nonneg zero_le_two h0)]
  congr 1
  ring

/-- (a) The stage-2 p-value that reuses stage-1 data is not conditionally super-uniform. -/
theorem pipeline_not_condSuperUniform : ¬ CondSuperUniform pipelineκ pipelineP₂ := by
  intro h
  have h1 := h (1 / 2) (1 / 2)
  have hset : {ω₂ : ℝ | pipelineP₂ (1 / 2) ω₂ ≤ 1 / 2} = univ := by
    ext x; simp [pipelineP₂]
  rw [hset] at h1
  simp only [pipelineκ, Kernel.const_apply] at h1
  have hu : unif01 univ = 1 := by simp [unif01, Real.volume_Icc]
  rw [hu] at h1
  have : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := h1
  rw [ENNReal.one_le_ofReal] at this
  norm_num at this

/-- (b) Under the pipeline model the threshold test has type I error exactly `ofReal (2α)`,
    strictly more than the budget `ofReal α`, for every `0 < α ≤ 1/4`, although the budget
    hypothesis `∫⁻ ofReal τ ∂unif01 ≤ ofReal α` holds. Exactly the p-clud premise fails. -/
theorem pipeline_inflates {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1 / 4) :
    ∫⁻ ω₁, ENNReal.ofReal (pipelineτ α ω₁) ∂unif01 ≤ ENNReal.ofReal α ∧
    (unif01 ⊗ₘ pipelineκ) {ω : ℝ × ℝ | pipelineP₂ ω.1 ω.2 ≤ pipelineτ α ω.1} =
      ENNReal.ofReal (2 * α) ∧
    ENNReal.ofReal α < (unif01 ⊗ₘ pipelineκ) {ω : ℝ × ℝ | pipelineP₂ ω.1 ω.2 ≤ pipelineτ α ω.1} := by
  have hset : {ω : ℝ × ℝ | pipelineP₂ ω.1 ω.2 ≤ pipelineτ α ω.1} =
      Iic (2 * α) ×ˢ (univ : Set ℝ) := by
    ext ⟨x, y⟩
    simp only [pipelineP₂, pipelineτ, mem_ofPred_eq, mem_prod, mem_Iic, mem_univ, and_true]
    by_cases hx : x ≤ 1 / 2
    · simp only [hx, ↓reduceIte]
    · simp only [hx, ↓reduceIte]
      constructor
      · intro h; linarith
      · intro h; linarith
  have hprob : (unif01 ⊗ₘ pipelineκ) {ω : ℝ × ℝ | pipelineP₂ ω.1 ω.2 ≤ pipelineτ α ω.1} =
      ENNReal.ofReal (2 * α) := by
    rw [hset, pipelineκ, Measure.compProd_const, Measure.prod_prod,
      unif01_Iic (by linarith)]
    have hu : unif01 univ = 1 := by simp [unif01, Real.volume_Icc]
    rw [hu, mul_one]
  refine ⟨(pipeline_budget h0.le).le, hprob, ?_⟩
  rw [hprob]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)

end Pipeline

end AdaptCert
