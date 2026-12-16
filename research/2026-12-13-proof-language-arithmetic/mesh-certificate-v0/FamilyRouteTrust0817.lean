import FamilyGeneralRoute0808
import Lean.Util.CollectFVars

open Lean Meta Elab Tactic

private def tryGeneralFamily (name : Name) (reverse : Bool) : TacticM Unit := withoutRecover do
  let goal ← getMainGoal
  let lemma ← mkConstWithFreshMVarLevels name
  let (args, _, _) ← forallMetaTelescopeReducing (← inferType lemma)
  let bridge := mkAppN lemma args
  let project := if reverse then ``Iff.mpr else ``Iff.mp
  let applyProof ← mkAppM project #[bridge]
  let more ← goal.apply applyProof
  let mut pending := []
  for a in args do
    let m := a.mvarId!
    unless (← m.isAssigned) do pending := pending ++ [m]
  setGoals (pending ++ more).eraseDups
  evalTactic (← `(tactic| all_goals exact?))

private partial def auditClosure (seen : FVarIdSet) (e : Expr) : MetaM FVarIdSet := do
  let e ← instantiateMVars e
  if e.hasMVar then throwError "unresolved metavariable in proof dependency"
  for c in e.getUsedConstants do
    if (← collectAxioms c).contains `sorryAx then
      throwError "sorryAx in proof or local dependency"
  let mut seen := seen
  for f in (collectFVars {} e).fvarIds do
    unless seen.contains f do
      seen := seen.insert f
      let decl ← f.getDecl
      seen ← auditClosure seen decl.type
      if let some v := decl.value? then
        seen ← auditClosure seen v
  return seen

elab "family_route_audited" : tactic => withMainContext do
  let env ← getEnv
  let root ← getMainGoal
  let starting ← getGoals
  unless starting.length == 1 do throwError "family_route_audited expects a single goal"
  let localEntries := (familyBridgeTag.ext.getState env).fold (fun a n => a.push n) #[]
  let mut candidates := localEntries
  for m in env.allImportedModuleNames do
    if let some i := env.getModuleIdx? m then
      candidates := candidates ++ familyBridgeTag.ext.getModuleEntries env i
  for n in (candidates.qsort Name.quickLt).extract 0 32 do
    for reverse in [false,true] do
      let saved ← saveState
      try
        tryGeneralFamily n reverse
        if (← getGoals).isEmpty then
          let proof ← instantiateMVars (Expr.mvar root)
          let _ ← auditClosure {} proof
          logInfo m!"family bridge: {n}"
          return
      catch _ => pure ()
      saved.restore
  throwError "No registered family bridge resolved all premises"

namespace FamilyRouteTrust0817
open FamilyGeneralRoute0808

inductive LicenseBox (x y : Nat) : Type where
  | box : x = y → LicenseBox x y

theorem honestLocalLet (x y : Nat) (wrapped : LicenseBox x y) (seed : Base x y) : Sealed x y := by
  let rule : x = y := match wrapped with | .box witness => witness
  family_route_audited

/-- error: No registered family bridge resolved all premises -/
#guard_msgs in
example : Sealed 0 1 := by family_route_audited

#print axioms honestLocalLet
end FamilyRouteTrust0817
