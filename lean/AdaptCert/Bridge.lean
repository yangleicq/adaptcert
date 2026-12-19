import AdaptCert.Soundness
import DGPType.Model

/-!
# AdaptCert.Bridge

Composition with `dgptype`: the premise of `fwer_le` (super-uniform null p-values) is discharged by
dgptype's proved contract `NullsUniform` for its Gaussian p-value DGP
(`DGPType.Model.nullsUniform_gaussianPValues`). The true nulls are the hypotheses with `μ_i = 0`;
the block correlation `ρ` may be negative, since a Bonferroni graph needs no joint assumption.
-/

open MeasureTheory DGPType DGPType.Model

namespace AdaptCert

/-- The p-value vector of hypotheses `Fin m` of a `gaussianPValues` DGP. -/
noncomputable def gaussianP (m : ℕ) (mu : List ℚ) (bs : List ℕ) (rho : ℚ) :
    (Key → ℝ) → Fin m → ℝ :=
  fun ω i => evalE (pvP mu bs rho i.1) ω

/-- The true nulls (`μ_i = 0`) of a `gaussianPValues` DGP. -/
def gaussianNulls (m : ℕ) (mu : List ℚ) : Finset (Fin m) :=
  Finset.univ.filter fun i => mu[i.1]? = some 0

/-- A certified graph applied to the p-values of a valid dgptype `gaussianPValues` DGP rejects a
    true null with probability at most `α`. -/
theorem fwer_gaussianPValues {m : ℕ} {mu : List ℚ} {bs : List ℕ} {rho : ℚ}
    (hv : pvValid m mu bs rho = true) {s0 : State m} (hcert : Certified s0) {α : ℝ}
    (hα : 0 ≤ α) :
    PE (RejectsSome α s0 (gaussianP m mu bs rho) (gaussianNulls m mu)) ≤ ENNReal.ofReal α := by
  refine fwer_le hcert hα PE _ _ fun i hi => ?_
  obtain ⟨m', mu', bs', rho', heq, hunif⟩ := nullsUniform_gaussianPValues m mu bs rho hv
  cases heq
  have hi0 : mu[i.1]? = some 0 := (Finset.mem_filter.mp hi).2
  exact superUniform_of_map (measurable_evalE _) (hunif i.1 i.2 hi0)

end AdaptCert
