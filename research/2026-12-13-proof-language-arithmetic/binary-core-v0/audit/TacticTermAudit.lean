import Lean
import BinaryFamily.TacticLesson

open Lean Elab Command

namespace PrimitiveAudit

partial def dependencies (env : Environment) (pending : List Name)
    (seen : NameSet := {}) : NameSet :=
  match pending with
  | [] => seen
  | name::pending =>
    if seen.contains name then dependencies env pending seen else
    let next :=
      match env.find? name with
      | none => []
      | some decl =>
        decl.type.getUsedConstants.toList ++
        ((decl.value? true).map (fun (e : Expr) => e.getUsedConstants.toList)).getD []
    dependencies env (next ++ pending) (seen.insert name)


partial def route (env : Environment) (target : Name)
    (queue : List (Name × List Name)) (seen : NameSet := {}) : Option (List Name) :=
  match queue with
  | [] => none
  | (n,path)::queue =>
    if n == target then some path.reverse else
    if seen.contains n then route env target queue seen else
    let more :=
      match env.find? n with
      | none => []
      | some decl => decl.type.getUsedConstants.toList ++
        ((decl.value? true).map (fun (e : Expr) => e.getUsedConstants.toList)).getD []
    route env target (queue ++ more.map (fun m => (m,m::path))) (seen.insert n)

run_cmd do
  let env ← getEnv
  let roots := [`TacticLesson.flipTwice, `TacticLesson.flipTwiceDirect,
    `TacticLesson.emptyPairCases, `TacticLesson.emptyPairTerm]
  let probes := [`Nat,`Nat.rec,`Nat.brecOn,`List,`List.rec,`List.brecOn,
    `Bool,`Bool.rec,`FamilyBinary.Bin,`FamilyBinary.Pos,`Eq,`Eq.rec,`Eq.ndrec,
    `propext,`Quot.sound]
  for root in roots do
    let d := dependencies env [root]
    logInfo m!"{root}: {probes.filter (fun c => d.contains c)}"
  let clean := dependencies env [`TacticLesson.emptyPairTerm]
  for target in [`Eq,`Eq.rec,`Eq.ndrec,`Nat] do
    logInfo m!"route to {target}: {route env target [(`TacticLesson.emptyPairTerm,[`TacticLesson.emptyPairTerm])]}"
  if clean.contains `Eq || clean.contains `Eq.rec || clean.contains `Eq.ndrec || clean.contains `Nat then
    throwError "unexpected explicit equality or Nat dependency in structural matching"
  let dem := dependencies env [`TacticLesson.emptyPairCases]
  unless dem.contains `Eq.ndrec do
    throwError "expected tactic-generated equality substitution in control example"
end PrimitiveAudit
