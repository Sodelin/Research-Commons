import FamilyVia0804
import Lean.Util.CollectAxioms

open Lean Elab Tactic

private def isBridge : Expr → Bool
  | .forallE _ _ body _ => isBridge body
  | e => e.isAppOf ``Iff

initialize familyBridgeTag : TagAttribute ← registerTagAttribute `family_bridge "Checked closed-interface bridge." (fun n => do
  let some decl := (← getEnv).find? n
    | throwError "Unknown family bridge"
  unless isBridge decl.type do throwError "A family bridge must state an iff"
  if (← collectAxioms n).contains `sorryAx then throwError "A family bridge depends on sorryAx")

elab "family_route" : tactic => do
  let env ← getEnv
  let localEntries := (familyBridgeTag.ext.getState env).fold (fun a n => a.push n) #[]
  let mut candidates := localEntries
  for m in env.allImportedModuleNames do
    if let some mi := env.getModuleIdx? m then
      candidates := candidates ++ familyBridgeTag.ext.getModuleEntries env mi
  -- Bounded choice over explicitly registered theorems, not global proof search.
  for n in (candidates.qsort Name.quickLt).extract 0 32 do
    let saved ← saveState
    let name := mkIdent n
    try
      evalTactic (← `(tactic| family_via $name:ident))
      if (← getGoals).isEmpty then
        logInfo m!"family bridge: {n}"
        return
    catch _ => pure ()
    saved.restore
  throwError "No registered family bridge closed the goal; no conclusion about nonderivability"
