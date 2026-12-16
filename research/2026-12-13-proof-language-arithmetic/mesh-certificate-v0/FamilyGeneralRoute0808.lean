import FamilyRegistryImport0805
import Lean.Util.FoldConsts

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

elab "family_route_general" : tactic => withMainContext do
  let env ← getEnv
  let root ← getMainGoal
  let starting ← getGoals
  unless starting.length == 1 do throwError "family_route_general expects a single goal"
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
          if proof.hasMVar then throwError "unsolved metavariable in family proof"
          for c in proof.getUsedConstants do
            if (← collectAxioms c).contains `sorryAx then
              throwError "unsupported sorryAx in family proof"
          logInfo m!"family bridge: {n}"
          return
      catch _ => pure ()
      saved.restore
  throwError "No registered family bridge resolved all premises"

namespace FamilyGeneralRoute0808
inductive Base (x y : Nat) : Prop where
  | witness : Base x y
inductive Sealed (x y : Nat) : Prop where
  | witness (permission : x=y) : Sealed x y

@[family_bridge] theorem gated (x y : Nat) (permission : x=y) :
    Base x y ↔ Sealed x y :=
  ⟨fun _ => .witness permission,fun _ => .witness⟩

theorem withLocalPermission (x y : Nat) (license : x=y) (seed : Base x y) :
    Sealed x y := by family_route_general

open BlindB9T5 in
theorem importedDifferentArity (x y : Tree) (p : J x y) :
    BlindK7Q3.J (readT x) (readT y) := by family_route_general

/-- error: No registered family bridge resolved all premises -/
#guard_msgs in
example : Sealed 0 1 := by family_route_general

theorem obstruction : ¬ Sealed 0 1 := by
  intro h
  cases h with
  | witness e => exact Nat.noConfusion e

#print axioms withLocalPermission
#print axioms importedDifferentArity
#print axioms obstruction
end FamilyGeneralRoute0808
