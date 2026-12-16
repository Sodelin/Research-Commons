import HornerQuotientSecant0200
import CompletedActualDerivative0200
set_option autoImplicit false
namespace CoefficientPole.OffCenterQuotientSecant0200
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (area)
open AdjacentSplice (Same same_trans)
open SymbolicResidual0015 (disp)
open HigherQuotientRemainder0050 (slots)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariateGuard0030 (quotient)
open EndpointMotion (add)
open OrientedCut (neg)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)

def read (p q : Row) (l k : Nat) (x y z : Value) :=
  HornerQuotientSecant0200.slope (slots p l x) (slots q k x) (disp x y) (disp x z)

private theorem negSame {x y : Value} (H : Same x y) : Same (neg x) (neg y) := by
  unfold Same OrientedCut.neg at *
  dsimp only at *
  rw [Int.neg_mul,Int.neg_mul,H]

/-- Translation by one fixed expansion center preserves the secant
    displacement between any two evaluation points. -/
theorem translation (x y z v : Value) : Same (area y z v) (area (disp x y) (disp x z) v) := by
  simp only [area,disp,EndpointMotion.add,AdjacentSplice.plus,AdjacentSplice.delta,OrientedCut.neg,Same,
    Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.neg_mul,Int.mul_neg,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

/-- With a fixed expansion center x, the regularized quotient's exact
    secant is valid between arbitrary evaluation points y and z in the
    guarded scalar domain, not only when one point is x. -/
theorem exact (p q : Row) (l k : Nat) (x y z : Value)
    (Y : (CompletedActualDerivative0200.poly q k x y).v≠0)
    (Z : (CompletedActualDerivative0200.poly q k x z).v≠0) :
    Same (area y z (read p q l k x y z))
      (add (quotient (suffix p l) (suffix q k) x z) (neg (quotient (suffix p l) (suffix q k) x y))) := by
  exact same_trans (translation ..)
    (same_trans (HornerQuotientSecant0200.exact (slots p l x) (slots q k x) (disp x y) (disp x z) Y Z)
      (carryAdd (prod (HigherQuotientRemainder0050.evalSlots p l x z)
        (WindowPacket.inv_same (HigherQuotientRemainder0050.evalSlots q k x z)))
        (negSame (prod (HigherQuotientRemainder0050.evalSlots p l x y)
          (WindowPacket.inv_same (HigherQuotientRemainder0050.evalSlots q k x y))))))

theorem diagonal (p q : Row) (l k : Nat) (x y : Value) :
    Same (read p q l k x y y) (CompletedActualDerivative0200.actual p q l k x y) :=
  HornerQuotientSecant0200.diagonal (slots p l x) (slots q k x) (disp x y)

#print axioms translation
#print axioms exact
#print axioms diagonal
end CoefficientPole.OffCenterQuotientSecant0200
