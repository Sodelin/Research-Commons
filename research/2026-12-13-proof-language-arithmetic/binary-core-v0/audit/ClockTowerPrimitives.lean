import Lean
import BinaryFamily.ClockTower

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
        ((decl.value? true).map (fun e => e.getUsedConstants.toList)).getD []
    dependencies env (next ++ pending) (seen.insert name)

run_cmd do
  let env ← getEnv
  let roots := [`ClockTower.observe, `ClockTower.observes_step,
    `ClockTower.all_clocks_suffice_without_count, `ClockTower.budget_recovers]
  let probes := [`Nat,`Nat.rec,`Nat.brecOn,`List,`List.rec,`List.brecOn,
    `Bool,`Bool.rec,`FamilyBinary.Bin,`FamilyBinary.Pos,`Eq,`Eq.rec,`Eq.ndrec,
    `propext,`Quot.sound]
  for root in roots do
    let d := dependencies env [root]
    logInfo m!"{root}: {probes.filter (fun c => d.contains c)}"
  let clean := dependencies env [`ClockTower.all_clocks_suffice_without_count]
  if clean.contains `Nat || clean.contains `Nat.rec then
    throwError "unexpected dependency on Nat in the count-free theorem"
  unless clean.contains `List.rec || clean.contains `List.brecOn do
    throwError "expected structural list recursion"
end PrimitiveAudit
