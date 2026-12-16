import SignedBasis0425
set_option autoImplicit false
namespace SignedBasisTwist0425
open SignedBasis0425

/-- Presence/absence of each formal generator in a normal word. -/
def bits : Q → Bool × Bool
  | .unit => (false,false)
  | .i => (true,false)
  | .j => (false,true)
  | .k => (true,true)

def shape : Bool × Bool → Q
  | (false,false) => .unit
  | (true,false) => .i
  | (false,true) => .j
  | (true,true) => .k

def sign : Bool → Sign
  | false => .plain
  | true => .flipped

/-- In (i^a j^b)(i^c j^d), swap j past i if b and c;
    flip also once for each repeated generator. No scalar arithmetic. -/
def compose (swap : Bool) (x y : Q) : H :=
  let (a,b) := bits x
  let (c,d) := bits y
  (sign (Bool.xor (Bool.xor (a && c) (swap && b && c)) (b && d)),
    shape (Bool.xor a c,Bool.xor b d))

theorem recoversTable (x y : Q) : compose true x y = qTable x y := by
  cases x <;> cases y <;> rfl

/-- Both square rules can remain unchanged while the swap rule changes.
    Thus anticommutation does real work; it is not forced by the names,
    signs, or separate generator squares. -/
theorem independentSwap :
    compose false .i .i = compose true .i .i ∧
    compose false .j .j = compose true .j .j ∧
    compose false .i .j = compose false .j .i ∧
    compose true .i .j ≠ compose true .j .i := by decide

def alternateMul (x y : H) : H :=
  let (s,v) := compose false x.2 y.2
  (x.1.act (y.1.act s),v)

theorem alternateAssociative (x y z : H) :
    alternateMul (alternateMul x y) z = alternateMul x (alternateMul y z) := by
  rcases x with ⟨sx,qx⟩
  rcases y with ⟨sy,qy⟩
  rcases z with ⟨sz,qz⟩
  cases sx <;> cases sy <;> cases sz <;> cases qx <;> cases qy <;> cases qz <;> rfl

theorem alternateCommutative (x y : H) :
    alternateMul x y = alternateMul y x := by
  rcases x with ⟨sx,qx⟩
  rcases y with ⟨sy,qy⟩
  cases sx <;> cases sy <;> cases qx <;> cases qy <;> rfl

#print axioms recoversTable
#print axioms independentSwap
#print axioms alternateAssociative
#print axioms alternateCommutative
end SignedBasisTwist0425
