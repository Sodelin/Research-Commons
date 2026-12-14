import Lean
import BinaryFamily.ClockShapeMatch
import BinaryFamily.TacticLesson
import BinaryFamily.CheckedProduction

open Lean Elab Command

namespace TacticDependencyControl

theorem default_simp (a : Int) (n : Nat) : a.toNat≤n ↔ a≤(n:Int) := by simp

theorem default_omega (a : Int) (n : Nat) : a.toNat≤n ↔ a≤(n:Int) := by omega

def intUpper (n : Nat) (z : Int) : Prop := z≤(n:Int)

-- Same type, no proof tactic, and no use of the stock Int.toNat_le.
theorem explicit_transport (a : Int) (n : Nat) :
    a.toNat≤n ↔ a≤(n:Int) :=
  let transport := congrArg (intUpper n) (Int.ofNat_toNat a)
  Iff.intro
    (fun h =>
      Int.le_trans (Int.le_max_left a 0)
        (Eq.mp transport (Int.ofNat_le.mpr h)))
    (fun h =>
      Int.ofNat_le.mp
        (Eq.mpr transport (Int.max_le.mpr ⟨h,Int.ofNat_nonneg n⟩)))

-- Same simplification tactic, now restricted to the audited route.
theorem restricted_simp (a : Int) (n : Nat) : a.toNat≤n ↔ a≤(n:Int) := by
  simp only [explicit_transport]

end TacticDependencyControl

namespace DependencyGate

/-- Include expression nodes that are not ordinary .const applications. -/
def namesIn : Expr → List Name
  | .const n _ => [n]
  | .proj n _ e => n :: namesIn e
  | .app f a => namesIn f ++ namesIn a
  | .lam _ t b _ | .forallE _ t b _ => namesIn t ++ namesIn b
  | .letE _ t v b _ => namesIn t ++ namesIn v ++ namesIn b
  | .mdata _ e => namesIn e
  | .lit (.natVal _) => [`Nat]
  | .lit (.strVal _) => [`String]
  | _ => []

def declarationEdges (info : ConstantInfo) : List Name :=
  let body := (info.value? true).map namesIn |>.getD []
  let structureEdges := match info with
    | .ctorInfo c => [c.induct]
    | .inductInfo i => i.ctors
    | .recInfo r => r.all ++ r.rules.flatMap (fun rule => rule.ctor :: namesIn rule.rhs)
    | _ => []
  namesIn info.type ++ body ++ structureEdges

structure Rules where
  permittedAxioms : List Name := []
  permittedQuotientPrimitives : List Name := []
  excludedNames : List Name := [`sorryAx,`Lean.ofReduceBool]
  /-- Optional exact baseline: review and pin names from a clean run.
      All permitted names are still traversed. Only the submitted root
      itself is exempt, so it can have a new name. -/
  permittedNames : Option (List Name) := none

structure Failure where
  reason : String
  /-- Leaf first, so reverse for a user-facing dependency path. -/
  trail : List Name
  deriving Inhabited, Repr

def violation (rules : Rules) (n : Name) (info : ConstantInfo) (isRoot : Bool) : Option String :=
  if rules.excludedNames.contains n then some "excluded declaration"
  else if info.isUnsafe || info.isPartial then some "unsafe or partial declaration"
  else if !isRoot && !(rules.permittedNames.map (fun ns => ns.contains n)).getD true then
    some "not in frozen dependency list"
  else match info with
    | .axiomInfo _ => if rules.permittedAxioms.contains n then none else some "unapproved axiom"
    | .quotInfo _ =>
      if rules.permittedQuotientPrimitives.contains n then none else some "unapproved quotient primitive"
    | _ => none

/-- Fail closed for a missing declaration. Inspect types, available bodies,
    constructors and represented recursor rules; never skip an approved
    helper's dependencies. This is CI metacode, not a new kernel. -/
partial def inspect (env : Environment) (rules : Rules)
    (todo : List (Name × List Name)) (seen : NameSet := {}) : Except Failure NameSet :=
  match todo with
  | [] => .ok seen
  | (n,path)::tail =>
    if seen.contains n then inspect env rules tail seen else
    match env.find? n with
    | none => .error ⟨"missing declaration",path⟩
    | some info =>
      match violation rules n info (path.length==1) with
      | some reason => .error ⟨reason,path⟩
      | none => inspect env rules
          (declarationEdges info |>.map (fun m => (m,m::path)) |>.append tail)
          (seen.insert n)

def audit (env : Environment) (rules : Rules) (root : Name) : Except Failure NameSet :=
  inspect env rules [(root,[root])]

theorem directlyChecked (b : Bool) : (!(!b)) = b :=
  TacticLesson.flipTwiceDirect b

theorem throughTactic (b : Bool) : (!(!b)) = b := by
  exact TacticLesson.flipTwiceDirect b

run_cmd do
  let env ← getEnv
  let tag := `ClockShapeMatch.recover_match
  let rules : Rules := {excludedNames := [`Eq,`Eq.rec,`Eq.ndrec,`Nat,`sorryAx,`Lean.ofReduceBool]}
  match audit env rules tag with
  | .ok _ => logInfo m!"ACCEPT clock recovery without Eq or Nat"
  | .error fail => throwError m!"unexpected reject: {repr fail}"
  match audit env rules `ClockShapeMatch.adapter_to_lean_eq with
  | .ok _ => throwError "equality adapter slipped through"
  | .error fail => logInfo m!"REJECT equality adapter: {fail.reason}; {fail.trail.reverse}"

  let onlyReflexive : Rules := {excludedNames := [`Eq.rec,`Eq.ndrec,`sorryAx,`Lean.ofReduceBool]}
  let baseline ← match audit env onlyReflexive `TacticLesson.flipTwiceDirect with
    | .ok names => pure names
    | .error fail => throwError m!"baseline failed: {repr fail}"
  let frozen := [`Unit.unit,`Bool.not,`TacticLesson.flipTwiceDirect.match_1,`cond.match_1,
    `Bool.true,`Unit,`Bool.casesOn,`PUnit,`Bool.rec,`Bool,`Eq.refl,`PUnit.unit,
    `Bool.false,`TacticLesson.flipTwiceDirect,`Eq]
  unless baseline.toList.all frozen.contains && frozen.all baseline.contains do
    throwError "the reviewed dependency baseline changed"
  let rules := {onlyReflexive with permittedNames := some frozen}
  match audit env rules `DependencyGate.throughTactic with
  | .ok _ => logInfo "ACCEPT tactic with only audited proof dependencies"
  | .error fail => throwError m!"audited tactic rejected: {repr fail}"
  match audit env onlyReflexive `TacticLesson.flipTwice with
  | .ok _ => throwError "default cases transport slipped through"
  | .error fail => logInfo m!"REJECT cases-generated transport: {fail.reason}; {fail.trail.reverse}"

theorem hiddenDependency (a : Int) (n : Nat) : a.toNat≤n ↔ a≤(n:Int) :=
  TacticDependencyControl.default_simp a n

run_cmd do
  let env ← getEnv
  let rules : Rules := {
    permittedAxioms := [`propext,`Quot.sound]
    permittedQuotientPrimitives := [`Quot,`Quot.mk,`Quot.ind,`Quot.lift]
  }
  match audit env rules `TacticDependencyControl.restricted_simp with
  | .ok _ => logInfo "ACCEPT restricted simp"
  | .error fail => throwError m!"restricted simp rejected: {repr fail}"
  match audit env rules `DependencyGate.hiddenDependency with
  | .ok _ => throwError "wrapped default simp escaped the policy"
  | .error fail =>
    unless fail.trail.head? == some `Classical.choice do
      throwError m!"failed for different reason: {repr fail}"
    logInfo m!"REJECT wrapped unapproved axiom: {fail.trail.reverse}"

run_cmd do
  let env ← getEnv
  let value (n : Name) : CommandElabM Expr := do
    let some decl := env.find? n | throwError m!"missing {n}"
    let some body := decl.value? true | throwError m!"missing body {n}"
    pure body
  let read ← value `CheckedProduction.direct
  for n in [`CheckedProduction.by_production,`CheckedProduction.by_tactic_alias] do
    let term ← value n
    unless term == read do
      throwError m!"{n} did not elaborate to the identical proof expression"
    match audit env {excludedNames := [`Eq,`Eq.rec,`Eq.ndrec,`Nat,`sorryAx,`Lean.ofReduceBool]} n with
    | .ok _ => logInfo m!"ACCEPT identical expression with no Nat or Eq: {n}"
    | .error fail => throwError m!"production exceeded dependency rules: {repr fail}"
end DependencyGate
