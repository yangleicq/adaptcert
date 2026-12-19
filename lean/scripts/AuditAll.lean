import AdaptCert
import Main

/-!
Whole-library axiom audit, run by `scripts/check_axioms.sh` via `lake env lean scripts/AuditAll.lean`.

Unlike the curated list in `AxiomAudit.lean`, this enumerates **every** constant defined in a
module of this package (`AdaptCert.*` and `Main`), so a `sorry` anywhere (including in a private
lemma or in the CLI) shows up as `sorryAx`. Comments and strings mentioning `sorry` do not.
Fails (via `throwError`) if any constant depends on an axiom other than `propext`,
`Classical.choice`, `Quot.sound`.
-/

open Lean Elab Command

private def ownModule (n : Name) : Bool :=
  n == `Main || (`AdaptCert).isPrefixOf n

#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless ownModule (env.header.moduleNames[idx.toNat]!) do continue
    let axs ← liftCoreM (collectAxioms n)
    checked := checked + 1
    let extra := axs.filter (fun a => !allowed.contains a)
    unless extra.isEmpty do bad := bad.push (n, extra)
  if checked == 0 then
    throwError "AuditAll: no constants found in package modules"
  unless bad.isEmpty do
    throwError s!"AuditAll: non-standard axioms:\n{bad.toList}"
  logInfo s!"AuditAll OK: {checked} constants checked"
