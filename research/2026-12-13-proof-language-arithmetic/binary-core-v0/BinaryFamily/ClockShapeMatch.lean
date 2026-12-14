import BinaryFamily.ClockTower

namespace ClockShapeMatch

open FamilyBinary ClockTower

def SameBit : Bool → Bool → Prop
  | false,false | true,true => True
  | _,_ => False

def SameReading : List Bool → List Bool → Prop
  | [],[] => True
  | a::as,b::bs => SameBit a b ∧ SameReading as bs
  | _,_ => False

def SamePos : Pos → Pos → Prop
  | .one,.one => True
  | .even a,.even b => SamePos a b
  | .odd a,.odd b => SamePos a b
  | _,_ => False

def SameState : Bin → Bin → Prop
  | .zero,.zero => True
  | .pos a,.pos b => SamePos a b
  | _,_ => False

def IsEmpty : Bin → Prop
  | .zero => True
  | .pos _ => False

/-- An observation plan drains a state by peeling it one constructor at
    a time. This is separate from an equality relation or a numeric bound. -/
def Drained : List Unit → Bin → Prop
  | [], b => IsEmpty b
  | _::plan, b => Drained plan (rest b)

/-- Explicit constructor eliminators avoid tactic-generated equality
    transports when generalizing indexed premises. -/
theorem rebuild_match : (a b : Bin) →
    SameBit (low a) (low b) → SameState (rest a) (rest b) → SameState a b
  | .zero, .zero, _, _ => True.intro
  | .zero, .pos .one, h, _ => h
  | .zero, .pos (.even _), _, t => t
  | .zero, .pos (.odd _), h, _ => h
  | .pos .one, .zero, h, _ => h
  | .pos .one, .pos .one, _, _ => True.intro
  | .pos .one, .pos (.even _), h, _ => h
  | .pos .one, .pos (.odd _), _, t => t
  | .pos (.even _), .zero, _, t => t
  | .pos (.even _), .pos .one, h, _ => h
  | .pos (.even _), .pos (.even _), _, t => t
  | .pos (.even _), .pos (.odd _), h, _ => h
  | .pos (.odd _), .zero, h, _ => h
  | .pos (.odd _), .pos .one, _, t => t
  | .pos (.odd _), .pos (.even _), h, _ => h
  | .pos (.odd _), .pos (.odd _), _, t => t

theorem empty_pair_match : (a b : Bin) → IsEmpty a → IsEmpty b → SameState a b
  | .zero,.zero,_,_ => True.intro
  | .zero,.pos _,_,hb => False.elim hb
  | .pos _,_,ha,_ => False.elim ha

/-- Each matching observation feeds one constructor step. -/
theorem recover_match : (plan : List Unit) → (a b : Bin) →
    Drained plan a → Drained plan b →
    SameReading (observe plan a) (observe plan b) → SameState a b
  | [],a,b,ha,hb,_ => empty_pair_match a b ha hb
  | _::tail,a,b,ha,hb,h =>
      rebuild_match a b h.1 (recover_match tail (rest a) (rest b) ha hb h.2)

theorem samePos_to_eq (a b : Pos) (h : SamePos a b) : a=b := by
  induction a generalizing b with
  | one => cases b <;> first | rfl | exact False.elim h
  | even a ih => cases b <;> first | exact congrArg Pos.even (ih _ h) | exact False.elim h
  | odd a ih => cases b <;> first | exact congrArg Pos.odd (ih _ h) | exact False.elim h

theorem adapter_to_lean_eq (a b : Bin) (h : SameState a b) : a=b := by
  cases a <;> cases b <;> first | rfl | exact congrArg Bin.pos (samePos_to_eq _ _ h) | exact False.elim h

#print axioms rebuild_match
#print axioms recover_match
#print axioms adapter_to_lean_eq
end ClockShapeMatch
