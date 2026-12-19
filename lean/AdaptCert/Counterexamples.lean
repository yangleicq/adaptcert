import AdaptCert.ConditionalError
import AdaptCert.AdaptiveClosure

/-!
# AdaptCert.Counterexamples

Constructive counterexamples inside the two-stage kernel framework `μ₁ ⊗ₘ κ`.  Each shows
*which hypothesis of the soundness theorems fails* and that type I error then inflates.

* `unif01_compProd_const`: bridge `unif01 ⊗ₘ Kernel.const ℝ unif01 = unif01.prod unif01`.
* `dataDependentWeights_condSuperUniform`: for the data-dependent-weights design the stage-2
  p-value is conditionally super-uniform (**the p-clud hypothesis of `combTest_le` holds**).
* `dataDependentWeights_budget_fails`: ... but the budget hypothesis `∫⁻ ofReal τ ≤ ofReal α`
  **fails**: `∫⁻ ofReal (τ ω₁) ∂unif01 = ofReal (2α − α²) > ofReal α`.
* `dataDependentWeights_inflates`: the rejection probability is exactly `ofReal (2α − α²)`
  `> ofReal α`.  (Choosing the weights `(1,0)` / `(0,1)` after seeing `p₁` is the analyst-chosen,
  data-dependent combination; the budget is the only failing assumption.)
* `omitClosure_fwer_inflates`: seamless two-arm selection with two true nulls whose
  intersection test is run at the *unadjusted* level `α` (closure/multiplicity omitted) has
  `FWER = ofReal (2α − α²) > ofReal α`.  The failing hypothesis is the Conditional Error
  Principle budget for the intersection `I0 = univ`.
* `bonferroniClosure_fwer_le`: the Bonferroni-closed family (intersection at `α/2` per arm)
  has `FWER ≤ ofReal α` (assumes only `0 ≤ α`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AdaptCert

/-! ### Preliminaries on `unif01` -/

instance : IsProbabilityMeasure unif01 :=
  ⟨by simp [unif01, Real.volume_Icc]⟩

/-- Bridge: composing with the constant kernel is the product measure. -/
theorem unif01_compProd_const :
    unif01 ⊗ₘ Kernel.const ℝ unif01 = unif01.prod unif01 :=
  Measure.compProd_const

/-- `U[0,1]` is super-uniform on every lower tail. -/
theorem unif01_Iic_le (u : ℝ) : unif01 (Iic u) ≤ ENNReal.ofReal u := by
  rw [Measure.restrict_apply measurableSet_Iic]
  calc volume (Iic u ∩ Icc (0 : ℝ) 1) ≤ volume (Icc 0 u) := by
        refine measure_mono fun x ⟨hx1, hx2⟩ => ⟨hx2.1, hx1⟩
    _ = ENNReal.ofReal u := by rw [Real.volume_Icc, sub_zero]

/-- Exact lower-tail mass on `[0,1]`. -/
theorem unif01_Iic_eq {u : ℝ} (h1 : u ≤ 1) :
    unif01 (Iic u) = ENNReal.ofReal u := by
  rw [Measure.restrict_apply measurableSet_Iic]
  have hset : Iic u ∩ Icc (0 : ℝ) 1 = Icc 0 u := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1', h2', _⟩ => ⟨h2', h1'⟩, fun ⟨h2', h1'⟩ => ⟨h1', h2', h1'.trans h1⟩⟩
  rw [hset, Real.volume_Icc, sub_zero]

/-- Exact upper-tail mass on `[0,1]`. -/
theorem unif01_Ioi_eq {u : ℝ} (h0 : 0 ≤ u) :
    unif01 (Ioi u) = ENNReal.ofReal (1 - u) := by
  rw [Measure.restrict_apply measurableSet_Ioi]
  have hset : Ioi u ∩ Icc (0 : ℝ) 1 = Ioc u 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨h1', _, h3'⟩ => ⟨h1', h3'⟩, fun ⟨h1', h3'⟩ => ⟨h1', h0.trans h1'.le, h3'⟩⟩
  rw [hset, Real.volume_Ioc]

/-! ### Counterexample 1: data-dependent combination weights -/

section DataDependentWeights

/-- Stage-1-determined rejection threshold for the stage-2 p-value: if `p₁ ≤ α` the analyst
    puts all weight on stage 1 (so stage 2 is rejected at threshold `1`), otherwise all weight on
    stage 2 (threshold `α`). -/
noncomputable def ddThreshold (α : ℝ) (ω₁ : ℝ) : ℝ := if ω₁ ≤ α then 1 else α

/-- Rejection region `p₂ ≤ τ(p₁)`. -/
def ddRegion (α : ℝ) : Set (ℝ × ℝ) := {ω | ω.2 ≤ ddThreshold α ω.1}

theorem measurableSet_ddRegion (α : ℝ) : MeasurableSet (ddRegion α) := by
  have hτ : Measurable (ddThreshold α) := by
    unfold ddThreshold
    exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  exact measurableSet_le measurable_snd (hτ.comp measurable_fst)

/-- **p-clud holds:** the stage-2 p-value `p₂ ω₁ ω₂ = ω₂` is conditionally super-uniform under
    the constant kernel `unif01`. -/
theorem dataDependentWeights_condSuperUniform :
    CondSuperUniform (Kernel.const ℝ unif01) (fun _ ω₂ => ω₂) := by
  intro ω₁ u
  rw [Kernel.const_apply]
  exact unif01_Iic_le u

/-- **The budget hypothesis of `combTest_le` fails:** for `0 < α < 1`,
    `∫⁻ ofReal (τ ω₁) ∂unif01 = ofReal (2α − α²) > ofReal α`. -/
theorem dataDependentWeights_budget_fails {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ∫⁻ ω₁, ENNReal.ofReal (ddThreshold α ω₁) ∂unif01 = ENNReal.ofReal (2 * α - α ^ 2) ∧
      ENNReal.ofReal α < ∫⁻ ω₁, ENNReal.ofReal (ddThreshold α ω₁) ∂unif01 := by
  have hval : ∫⁻ ω₁, ENNReal.ofReal (ddThreshold α ω₁) ∂unif01
      = ENNReal.ofReal (2 * α - α ^ 2) := by
    have hpt : ∀ x, ENNReal.ofReal (ddThreshold α x)
        = (Iic α).indicator (fun _ => (1 : ℝ≥0∞)) x
          + (Ioi α).indicator (fun _ => ENNReal.ofReal α) x := by
      intro x
      by_cases hx : x ≤ α
      · have : x ∉ Ioi α := fun h => absurd (mem_Ioi.mp h) (not_lt.mpr hx)
        simp [ddThreshold, hx]
      · have h' : x ∈ Ioi α := mem_Ioi.mpr (not_le.mp hx)
        have : x ∉ Iic α := hx
        simp [ddThreshold, hx, indicator_of_mem h']
    simp_rw [hpt]
    rw [lintegral_add_left (measurable_const.indicator measurableSet_Iic),
      lintegral_indicator_const measurableSet_Iic, lintegral_indicator_const measurableSet_Ioi,
      unif01_Iic_eq h1.le, unif01_Ioi_eq h0.le, one_mul,
      ← ENNReal.ofReal_mul h0.le, ← ENNReal.ofReal_add h0.le (mul_nonneg h0.le (by linarith))]
    congr 1; ring
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by nlinarith)

/-- Up to the null set `{p₂ > 1}`, the data-dependent-weights region is `naiveRetest α`. -/
theorem ddRegion_ae_eq_naiveRetest (α : ℝ) :
    ddRegion α =ᵐ[unif01.prod unif01] naiveRetest α := by
  have hnull : (unif01.prod unif01) (univ ×ˢ Ioi (1 : ℝ)) = 0 := by
    rw [Measure.prod_prod]
    have : unif01 (Ioi (1 : ℝ)) = 0 := by
      rw [Measure.restrict_apply measurableSet_Ioi]
      have hempty : Ioi (1 : ℝ) ∩ Icc 0 1 = ∅ :=
        eq_empty_of_forall_notMem fun x ⟨hx1, hx2⟩ => absurd hx2.2 (not_le.mpr hx1)
      rw [hempty, measure_empty]
    simp [this]
  have hsub : {x : ℝ × ℝ | x ∈ ddRegion α ↔ x ∈ naiveRetest α}ᶜ ⊆ univ ×ˢ Ioi (1 : ℝ) := by
    rintro ⟨x, y⟩ hxy
    simp only [mem_prod, mem_univ, mem_Ioi, true_and]
    by_contra hy
    have hy' : y ≤ 1 := not_lt.mp hy
    apply hxy
    by_cases hx : x ≤ α
    · simp [ddRegion, naiveRetest, ddThreshold, hx, hy']
    · simp [ddRegion, naiveRetest, ddThreshold, hx]
  exact measure_mono_null hsub hnull

/-- **Type I error inflation:** for `0 < α < 1`, data-dependent weight choice rejects with
    probability exactly `ofReal (2α − α²) > ofReal α`, under `μ₁ ⊗ₘ κ` with `μ₁ = unif01`,
    `κ = const unif01`. -/
theorem dataDependentWeights_inflates {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (unif01 ⊗ₘ Kernel.const ℝ unif01) (ddRegion α) = ENNReal.ofReal (2 * α - α ^ 2) ∧
      ENNReal.ofReal α < (unif01 ⊗ₘ Kernel.const ℝ unif01) (ddRegion α) := by
  have hval : (unif01 ⊗ₘ Kernel.const ℝ unif01) (ddRegion α)
      = ENNReal.ofReal (2 * α - α ^ 2) := by
    rw [unif01_compProd_const, measure_congr (ddRegion_ae_eq_naiveRetest α),
      naive_retest_prob h0.le h1.le]
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by nlinarith)

end DataDependentWeights

/-! ### Counterexample 2: omitting the adjusted intersection test

Two hypotheses whose intersection is tested at the unadjusted level `α`, which is what a closed
test without an adjusted intersection test does. The example has no adaptation and no arm
selection: the kernel is constant and the rejection region reads stage 1 only. -/

section ClosureOmission

/-- Stage-1 p-value of arm `i : Fin 2`, where `ω₁ = (p_a, p_b)`. -/
def armP (i : Fin 2) (ω₁ : ℝ × ℝ) : ℝ := if i = 0 then ω₁.1 else ω₁.2

/-- Omitted-closure local tests: every intersection `J` is tested at the *unadjusted* level `α`
    (reject if some arm in `J` has stage-1 p-value `≤ α`). -/
def Romit (α : ℝ) (J : Finset (Fin 2)) : Set ((ℝ × ℝ) × ℝ) :=
  {ω | ∃ i ∈ J, armP i ω.1 ≤ α}

/-- Bonferroni-closed local tests: the full intersection is tested at `α/2` per arm; singletons
    keep level `α`. -/
def Rbonf (α : ℝ) (J : Finset (Fin 2)) : Set ((ℝ × ℝ) × ℝ) :=
  if J = Finset.univ then {ω | ∃ i, armP i ω.1 ≤ α / 2} else Romit α J

/-- With local tests `Romit`, closed testing rejects some null iff some arm has `p_i ≤ α`. -/
theorem closedRejectsSome_Romit (α : ℝ) :
    ClosedRejectsSome (Romit α) Finset.univ = {ω | ∃ i, armP i ω.1 ≤ α} := by
  ext ω
  constructor
  · rintro ⟨i, -, h⟩
    obtain ⟨j, hj, hle⟩ := h {i} (Finset.mem_singleton_self i)
    rw [Finset.mem_singleton] at hj
    exact ⟨i, hj ▸ hle⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ i, fun J hiJ => ⟨i, hiJ, hi⟩⟩

/-- **FWER inflation from omitting the closure.**  Two true nulls, independent `U[0,1]`
    stage-1 p-values, intersection tested at unadjusted `α`: the FWER of
    `ClosedRejectsSome (Romit α) univ` is exactly `ofReal (2α − α²) > ofReal α`.  The failing
    hypothesis is the Conditional Error Principle budget for `I0 = univ`. -/
theorem omitClosure_fwer_inflates {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    ((unif01.prod unif01) ⊗ₘ Kernel.const (ℝ × ℝ) unif01)
        (ClosedRejectsSome (Romit α) Finset.univ) = ENNReal.ofReal (2 * α - α ^ 2) ∧
      ENNReal.ofReal α < ((unif01.prod unif01) ⊗ₘ Kernel.const (ℝ × ℝ) unif01)
        (ClosedRejectsSome (Romit α) Finset.univ) := by
  have hset : ClosedRejectsSome (Romit α) Finset.univ = naiveRetest α ×ˢ (univ : Set ℝ) := by
    rw [closedRejectsSome_Romit]
    ext ⟨⟨a, b⟩, c⟩
    simp [Fin.exists_fin_two, armP, naiveRetest]
  have hval : ((unif01.prod unif01) ⊗ₘ Kernel.const (ℝ × ℝ) unif01)
      (ClosedRejectsSome (Romit α) Finset.univ) = ENNReal.ofReal (2 * α - α ^ 2) := by
    rw [Measure.compProd_const, hset, Measure.prod_prod, measure_univ, mul_one,
      naive_retest_prob h0.le h1.le]
  refine ⟨hval, ?_⟩
  rw [hval]
  exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by nlinarith)

/-- **Bonferroni-closed family controls FWER.**  Testing `H_{01}` at `α/2` per arm gives
    `FWER ≤ ofReal α` (assumes only `0 ≤ α`). -/
theorem bonferroniClosure_fwer_le {α : ℝ} (h0 : 0 ≤ α) :
    ((unif01.prod unif01) ⊗ₘ Kernel.const (ℝ × ℝ) unif01)
        (ClosedRejectsSome (Rbonf α) Finset.univ) ≤ ENNReal.ofReal α := by
  refine (measure_mono (closedRejectsSome_subset (Rbonf α) Finset.univ)).trans ?_
  have hset : Rbonf α Finset.univ
      = ((Iic (α / 2) ×ˢ (univ : Set ℝ)) ∪ ((univ : Set ℝ) ×ˢ Iic (α / 2))) ×ˢ
        (univ : Set ℝ) := by
    simp only [Rbonf, ite_true]
    ext ⟨⟨a, b⟩, c⟩
    simp [Fin.exists_fin_two, armP]
  rw [Measure.compProd_const, hset, Measure.prod_prod, measure_univ, mul_one]
  refine (measure_union_le _ _).trans ?_
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
  calc unif01 (Iic (α / 2)) + unif01 (Iic (α / 2))
      ≤ ENNReal.ofReal (α / 2) + ENNReal.ofReal (α / 2) := add_le_add (unif01_Iic_le _) (unif01_Iic_le _)
    _ = ENNReal.ofReal α := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

end ClosureOmission

end AdaptCert
