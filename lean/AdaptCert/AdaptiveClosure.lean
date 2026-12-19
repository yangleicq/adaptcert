import AdaptCert.ConditionalError
import AdaptCert.Graph
import AdaptCert.Soundness

/-!
# AdaptCert.AdaptiveClosure

Strong FWER control for two-stage adaptive multi-hypothesis clinical trial designs (seamless
Phase 2/3 treatment selection, adaptive population enrichment, and adaptive graphical procedures):

* `ClosedRejects R ω i`: hypothesis `H_i` is rejected by the closed-testing procedure iff every
  intersection `J ∋ i` is rejected by its local adaptive test `R J`.
* `adaptive_closed_fwer_le`: **Adaptive Closed Testing** (Posch et al. 2005; Bretz et al. 2006;
  Brannath et al. 2009). Even when arms or subgroups are dropped/selected using stage-1 data,
  strong FWER is at most `α` whenever each intersection `J` satisfies the Conditional Error
  Principle with budget `α`.
* `graphW`, `bonfLocal`, `graph_run_closed`, `rejectsSome_subset_closed`: **the graphical
  shortcut is a closed test.** Local intersection tests are weighted Bonferroni tests with an
  arbitrary weight function `W : Finset (Fin m) → Fin m → ℝ` (`bonfLocal α W q J` rejects iff some
  `j ∈ J` has `q j ≤ α * W J j`). For a `Commutes`/`Mono` graph the weight function is
  `graphW s0 J j = (stateOf s0 J).w j`, and every rejection of a valid run is a rejection of the
  closed test with these local tests. Assumes only `Commutes s0`, `Mono s0`, `0 ≤ α`.
* `preCondError`, `preCondError_lintegral_le`: the **pre-planned conditional error computed from
  a budgeted weight function.** For a pre-planned stage-2 kernel `κ₀` and pre-planned
  combination p-values `q`, the conditional error of the intersection test `bonfLocal α W q I0`
  integrates to at most `α`. Assumes the budget of the true-null intersection (`0 ≤ W I0 j` and
  `∑_{j ∈ I0} W I0 j ≤ 1`; `graphW_budget` derives it from `Certified s0`), `0 ≤ α`,
  s-finiteness, measurability of the local test, and marginal super-uniformity of `q i`
  (`i ∈ I0`) under the pre-planned law `μ₁ ⊗ₘ κ₀`. The `∫⁻ ≤ α` bound is proved (union bound
  plus the budget), not assumed.
* `adaptive_graph_fwer_le`: **Adaptive graphical testing by the conditional error principle**
  (Klinglmueller, Posch & Koenig 2014). A design adapted at the interim (any kernel `κ`, any
  adapted local tests `R`) controls strong FWER at `α` if the adapted test for the true-null
  intersection has conditional error at most the pre-planned conditional error
  (`preCondError`) a.e. What remains assumed: validity of the pre-planned p-values and that
  interim CEP inequality; the budget is a hypothesis on the weights, not on the data.
* `adaptive_graph_nonadaptive_fwer_le`, `graph_fwer_le_prod`: the non-adaptive case `κ = κ₀`,
  `R I0 = bonfLocal α W q I0` (CEP by `le_refl`): the closed test and, through the shortcut
  inclusion, the graphical procedure itself have FWER at most `α`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace AdaptCert

variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
variable {m : ℕ}

/-- Closed-testing rejection: `H_i` is rejected on `ω = (ω₁, ω₂)` iff every intersection
    `J` containing `i` is rejected by its local adaptive test `R J`. -/
def ClosedRejects (R : Finset (Fin m) → Set (Ω₁ × Ω₂)) (ω : Ω₁ × Ω₂) (i : Fin m) : Prop :=
  ∀ J : Finset (Fin m), i ∈ J → ω ∈ R J

/-- Event that the closed-testing procedure rejects at least one true null in `I0`. -/
def ClosedRejectsSome (R : Finset (Fin m) → Set (Ω₁ × Ω₂)) (I0 : Finset (Fin m)) :
    Set (Ω₁ × Ω₂) :=
  {ω | ∃ i ∈ I0, ClosedRejects R ω i}

/-- Deterministic core of closed testing (Marcus, Peritz & Gabriel 1976): rejecting any true null
    `i ∈ I0` forces the true-null intersection `H_{I0}` to be rejected. -/
theorem closedRejectsSome_subset (R : Finset (Fin m) → Set (Ω₁ × Ω₂)) (I0 : Finset (Fin m)) :
    ClosedRejectsSome R I0 ⊆ R I0 := by
  rintro ω ⟨i, hi, hrej⟩
  exact hrej I0 hi

/-- **Adaptive Closed Testing (Posch et al. 2005; Bretz et al. 2006; Brannath et al. 2009).**
    If the local adaptive test `R I0` for the true-null intersection `I0` satisfies the
    Conditional Error Principle at level `α`, then the strong FWER of the closed-testing
    procedure is at most `α`, regardless of stage-1-dependent arm dropping, enrichment, or
    sample-size re-estimation. -/
theorem adaptive_closed_fwer_le {μ₁ : Measure Ω₁} [SFinite μ₁] {κ : Kernel Ω₁ Ω₂}
    [IsSFiniteKernel κ] (R : Finset (Fin m) → Set (Ω₁ × Ω₂))
    {I0 : Finset (Fin m)} {A : Ω₁ → ℝ≥0∞} {α : ℝ}
    (hR : MeasurableSet (R I0))
    (hcond : ∀ᵐ ω₁ ∂μ₁, κ ω₁ (Prod.mk ω₁ ⁻¹' R I0) ≤ A ω₁)
    (hA : ∫⁻ ω₁, A ω₁ ∂μ₁ ≤ ENNReal.ofReal α) :
    (μ₁ ⊗ₘ κ) (ClosedRejectsSome R I0) ≤ ENNReal.ofReal α := by
  calc (μ₁ ⊗ₘ κ) (ClosedRejectsSome R I0)
      ≤ (μ₁ ⊗ₘ κ) (R I0) := measure_mono (closedRejectsSome_subset R I0)
    _ ≤ ENNReal.ofReal α := condError_le hR hcond hA

/-! ### The graphical shortcut is a closed weighted-Bonferroni test -/

/-- **Shortcut ⊆ closed test.** For a `Commutes`/`Mono` graph, if a valid run rejects `H_i`, then
    for every intersection `J ∋ i` some `j ∈ J` has `p_j ≤ α · w_j(J)`, where `w(J)` is the
    graph of the intersection `H_J`: every graphical rejection is a rejection of the closed
    weighted-Bonferroni test. -/
theorem graph_run_closed {s0 : State m} (hc : Commutes s0) (hm : Mono s0) {α : ℝ} (hα : 0 ≤ α)
    {p : Fin m → ℝ} {run : List (Fin m)} (hv : ValidRun α p s0 Finset.univ run)
    {i : Fin m} (hi : i ∈ run) :
    ∀ J : Finset (Fin m), i ∈ J → ∃ j ∈ J, p j ≤ α * ((stateOf s0 J).w j : ℝ) := by
  intro J hiJ
  rw [← stateOf_univ s0] at hv
  exact run_rejects_null hc hm hα p J run Finset.univ (Finset.subset_univ _) hv ⟨i, hi, hiJ⟩

/-- The intersection weights of the graph `s0` as a weight function: `graphW s0 J j` is the
    weight of `H_j` in the graph of the intersection hypothesis `H_J`. -/
def graphW (s0 : State m) (J : Finset (Fin m)) (j : Fin m) : ℝ := ((stateOf s0 J).w j : ℝ)

/-- A certified graph has a valid weight budget on every intersection. -/
theorem graphW_budget {s0 : State m} (hcert : Certified s0) (J : Finset (Fin m)) :
    (∀ j ∈ J, 0 ≤ graphW s0 J j) ∧ ∑ j ∈ J, graphW s0 J j ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := hcert.2.2 J
  refine ⟨fun j hj => ?_, ?_⟩
  · unfold graphW; exact_mod_cast hnn j hj
  · unfold graphW; exact_mod_cast hsum

/-- Local weighted-Bonferroni test of the intersection `H_J` with the weights `W J` (the weights
    of the intersection hypothesis, `W : Finset (Fin m) → Fin m → ℝ`), applied to the
    (pre-planned) p-values `q`. -/
def bonfLocal {Ω : Type*} (α : ℝ) (W : Finset (Fin m) → Fin m → ℝ) (q : Ω → Fin m → ℝ)
    (J : Finset (Fin m)) : Set Ω :=
  {ω | ∃ j ∈ J, q ω j ≤ α * W J j}

/-- The local weighted-Bonferroni test of measurable p-values is measurable. -/
theorem measurableSet_bonfLocal {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {W : Finset (Fin m) → Fin m → ℝ} {q : Ω → Fin m → ℝ}
    (hq : ∀ j, Measurable (fun ω => q ω j)) (J : Finset (Fin m)) :
    MeasurableSet (bonfLocal α W q J) := by
  have : bonfLocal α W q J = ⋃ j ∈ J, {ω | q ω j ≤ α * W J j} := by
    ext ω; simp [bonfLocal]
  rw [this]
  exact Finset.measurableSet_biUnion _ fun j _ => measurableSet_le (hq j) measurable_const

omit [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] in
/-- Every graphical rejection of a true null is a closed-test rejection of the weighted-Bonferroni
    local tests `bonfLocal α (graphW s0)`. -/
theorem rejectsSome_subset_closed {s0 : State m} (hc : Commutes s0) (hm : Mono s0) {α : ℝ}
    (hα : 0 ≤ α) (q : Ω₁ × Ω₂ → Fin m → ℝ) (I0 : Finset (Fin m)) :
    RejectsSome α s0 q I0 ⊆ ClosedRejectsSome (bonfLocal α (graphW s0) q) I0 := by
  rintro ω ⟨run, hv, i, hi, hiI⟩
  exact ⟨i, hiI, fun J hiJ => graph_run_closed hc hm hα hv hi J hiJ⟩

/-! ### Pre-planned conditional error computed from a budgeted weight function -/

/-- Pre-planned conditional error of the intersection test `bonfLocal α W q J` given stage-1
    data `ω₁`, under the pre-planned stage-2 kernel `κ₀`. -/
noncomputable def preCondError (α : ℝ) (W : Finset (Fin m) → Fin m → ℝ) (κ₀ : Kernel Ω₁ Ω₂)
    (q : Ω₁ × Ω₂ → Fin m → ℝ) (J : Finset (Fin m)) : Ω₁ → ℝ≥0∞ :=
  fun ω₁ => κ₀ ω₁ (Prod.mk ω₁ ⁻¹' bonfLocal α W q J)

/-- **The conditional error budget of a budgeted weight function is `α`.** The expected
    pre-planned conditional error of the true-null intersection test is at most `α`: the integral
    is the pre-planned probability of `bonfLocal α W q I0`, bounded by the union bound, marginal
    super-uniformity of the pre-planned p-values `q i` (`i ∈ I0`) and the budget
    `∑_{j ∈ I0} W I0 j ≤ 1`. Assumed: that budget (with `0 ≤ W I0 j`), `0 ≤ α`, s-finiteness,
    measurability of the local test, and super-uniformity of `q i` under `μ₁ ⊗ₘ κ₀`. -/
theorem preCondError_lintegral_le {μ₁ : Measure Ω₁} [SFinite μ₁] {κ₀ : Kernel Ω₁ Ω₂}
    [IsSFiniteKernel κ₀] {W : Finset (Fin m) → Fin m → ℝ} {α : ℝ} (hα : 0 ≤ α)
    {q : Ω₁ × Ω₂ → Fin m → ℝ} {I0 : Finset (Fin m)}
    (hW0 : ∀ j ∈ I0, 0 ≤ W I0 j) (hW1 : ∑ j ∈ I0, W I0 j ≤ 1)
    (hmeas : MeasurableSet (bonfLocal α W q I0))
    (hsu : ∀ i ∈ I0, SuperUniform (μ₁ ⊗ₘ κ₀) (fun ω => q ω i)) :
    ∫⁻ ω₁, preCondError α W κ₀ q I0 ω₁ ∂μ₁ ≤ ENNReal.ofReal α := by
  have hb : ∫⁻ ω₁, preCondError α W κ₀ q I0 ω₁ ∂μ₁ = (μ₁ ⊗ₘ κ₀) (bonfLocal α W q I0) :=
    (Measure.compProd_apply hmeas).symm
  rw [hb]
  calc (μ₁ ⊗ₘ κ₀) (bonfLocal α W q I0)
      = (μ₁ ⊗ₘ κ₀) (⋃ i ∈ I0, {ω | q ω i ≤ α * W I0 i}) := by
        congr 1; ext ω; simp [bonfLocal]
    _ ≤ ∑ i ∈ I0, (μ₁ ⊗ₘ κ₀) {ω | q ω i ≤ α * W I0 i} := measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ I0, ENNReal.ofReal (α * W I0 i) := Finset.sum_le_sum fun i hi => hsu i hi _
    _ = ENNReal.ofReal (∑ i ∈ I0, α * W I0 i) :=
        (ENNReal.ofReal_sum_of_nonneg fun i hi => mul_nonneg hα (hW0 i hi)).symm
    _ ≤ ENNReal.ofReal α := by
        apply ENNReal.ofReal_le_ofReal
        rw [← Finset.mul_sum]
        nlinarith

/-- **Adaptive graphical testing by the conditional error principle (Klinglmueller, Posch &
    Koenig 2014).** Let `W` be a weight function with a valid budget on the true-null
    intersection, `κ₀` the pre-planned stage-2 kernel and `q` the pre-planned combination
    p-values. After an arbitrary interim adaptation (any stage-2 kernel `κ`, any adapted local
    tests `R`), the closed test has strong FWER at most `α` provided the adapted test of the
    true-null intersection has conditional error at most the pre-planned conditional error
    `preCondError α W κ₀ q I0` a.e. (`hcep`). The conditional error budget is *computed from the
    weights* (`preCondError_lintegral_le`), not assumed. Remaining assumptions: super-uniformity
    of the pre-planned p-values `q i` (`i ∈ I0`) under the pre-planned law, measurability, and
    the interim CEP inequality `hcep`. -/
theorem adaptive_graph_fwer_le {μ₁ : Measure Ω₁} [SFinite μ₁] {κ₀ κ : Kernel Ω₁ Ω₂}
    [IsSFiniteKernel κ₀] [IsSFiniteKernel κ] {W : Finset (Fin m) → Fin m → ℝ} {α : ℝ}
    (hα : 0 ≤ α) {q : Ω₁ × Ω₂ → Fin m → ℝ} {I0 : Finset (Fin m)}
    (hW0 : ∀ j ∈ I0, 0 ≤ W I0 j) (hW1 : ∑ j ∈ I0, W I0 j ≤ 1)
    (hmeas : MeasurableSet (bonfLocal α W q I0))
    (hsu : ∀ i ∈ I0, SuperUniform (μ₁ ⊗ₘ κ₀) (fun ω => q ω i))
    (R : Finset (Fin m) → Set (Ω₁ × Ω₂)) (hR : MeasurableSet (R I0))
    (hcep : ∀ᵐ ω₁ ∂μ₁, κ ω₁ (Prod.mk ω₁ ⁻¹' R I0) ≤ preCondError α W κ₀ q I0 ω₁) :
    (μ₁ ⊗ₘ κ) (ClosedRejectsSome R I0) ≤ ENNReal.ofReal α :=
  adaptive_closed_fwer_le R hR hcep (preCondError_lintegral_le hα hW0 hW1 hmeas hsu)

/-- **Non-adaptive sanity check.** With `κ = κ₀` and local tests whose true-null member is
    `bonfLocal α W q I0` the CEP check holds by `le_refl`: the closed weighted-Bonferroni test
    with a budgeted weight function has FWER at most `α`. -/
theorem adaptive_graph_nonadaptive_fwer_le {μ₁ : Measure Ω₁} [SFinite μ₁] {κ₀ : Kernel Ω₁ Ω₂}
    [IsSFiniteKernel κ₀] {W : Finset (Fin m) → Fin m → ℝ} {α : ℝ} (hα : 0 ≤ α)
    {q : Ω₁ × Ω₂ → Fin m → ℝ} {I0 : Finset (Fin m)}
    (hW0 : ∀ j ∈ I0, 0 ≤ W I0 j) (hW1 : ∑ j ∈ I0, W I0 j ≤ 1)
    (hmeas : MeasurableSet (bonfLocal α W q I0))
    (hsu : ∀ i ∈ I0, SuperUniform (μ₁ ⊗ₘ κ₀) (fun ω => q ω i))
    (R : Finset (Fin m) → Set (Ω₁ × Ω₂)) (hR : R I0 = bonfLocal α W q I0) :
    (μ₁ ⊗ₘ κ₀) (ClosedRejectsSome R I0) ≤ ENNReal.ofReal α :=
  adaptive_graph_fwer_le hα hW0 hW1 hmeas hsu R (hR ▸ hmeas)
    (Filter.Eventually.of_forall fun ω₁ => by rw [hR]; exact le_refl _)

/-- Through the shortcut inclusion, the graphical procedure itself (every rejection order) has
    FWER at most `α` in the non-adaptive case, for a certified graph `s0`. -/
theorem graph_fwer_le_prod {μ₁ : Measure Ω₁} [SFinite μ₁] {κ₀ : Kernel Ω₁ Ω₂}
    [IsSFiniteKernel κ₀] {s0 : State m} (hcert : Certified s0) {α : ℝ} (hα : 0 ≤ α)
    {q : Ω₁ × Ω₂ → Fin m → ℝ} {I0 : Finset (Fin m)}
    (hmeas : MeasurableSet (bonfLocal α (graphW s0) q I0))
    (hsu : ∀ i ∈ I0, SuperUniform (μ₁ ⊗ₘ κ₀) (fun ω => q ω i)) :
    (μ₁ ⊗ₘ κ₀) (RejectsSome α s0 q I0) ≤ ENNReal.ofReal α :=
  (measure_mono (rejectsSome_subset_closed hcert.1 hcert.2.1 hα q I0)).trans
    (adaptive_graph_nonadaptive_fwer_le hα (graphW_budget hcert I0).1 (graphW_budget hcert I0).2
      hmeas hsu (bonfLocal α (graphW s0) q) rfl)

end AdaptCert
