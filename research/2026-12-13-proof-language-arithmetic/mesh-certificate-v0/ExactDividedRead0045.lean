import SymbolicQuotientSecant0040
set_option autoImplicit false
namespace CoefficientPole.ExactDividedRead0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedLeadingBivariate0010 (suffix)
open SymbolicQuotientIncrement0040 (cross stock)
open SymbolicResidual0015 (disp)
open NamedBivariateGuard0030 (quotient)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open RationalProgram (inv)
local notation "M" => RealLinear.mul

def change (p q : Row) (l k : Nat) (x y : Value) : Value :=
  add (quotient (suffix p l) (suffix q k) x y)
      (neg (quotient (suffix p l) (suffix q k) x x))

def divided (p q : Row) (l k : Nat) (x y : Value) : Value :=
  M (change p q l k x y) (inv (disp x y))

theorem unequal (x y : Value) : ¬Same x y → (disp x y).v≠0 := by
  intro D E
  apply D
  change y.v*x.d + -x.v*y.d = 0 at E
  change x.v*y.d=y.v*x.d
  rw [Int.neg_mul] at E
  omega

/-- On actual nonzero displacements the regularized symbolic candidate
    equals the literal divided difference, not just its limit. -/
theorem exact (p q : Row) (l k : Nat) (x y : Value)
    (G : (suffix q k x y).v≠0) (D : (suffix q k x x).v≠0) (H : ¬Same x y) :
    Same (divided p q l k x y) (quotient (cross p q l k) (stock q k) x y) := by
  let z := quotient (cross p q l k) (stock q k) x y
  let h := disp x y
  exact same_trans (prod (SymbolicQuotientSecant0040.exactChange p q l k x y G D) rfl)
    (CancelledHoleAudit2325.cancel_mul_inv h z (unequal x y H))

#print axioms exact
end CoefficientPole.ExactDividedRead0045
