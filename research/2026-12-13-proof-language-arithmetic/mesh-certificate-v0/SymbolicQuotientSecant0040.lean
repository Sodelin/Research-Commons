import SymbolicQuotientIncrement0040
set_option autoImplicit false
namespace CoefficientPole.SymbolicQuotientSecant0040
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedLeadingBivariate0010 (suffix)
open SymbolicQuotientIncrement0040 (cross stock exactCross)
open SymbolicResidual0015 (disp)
open NamedBivariateGuard0030 (quotient)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open RationalProgram (inv)
local notation "M" => RealLinear.mul

private theorem subCommon (a b c : Value) :
    Same (add (M a c) (neg (M b c))) (M (add a (neg b)) c) := by
  simp [Same,RealLinear.mul,add,AdjacentSplice.plus,OrientedCut.neg,
    Int.mul_neg,Int.neg_mul,Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

private theorem negSame {x y : Value} (H : Same x y) : Same (neg x) (neg y) := by
  unfold Same OrientedCut.neg at *
  dsimp only at *
  rw [Int.neg_mul,Int.neg_mul,H]

private theorem difference (a b c d : Value) (B : b.v≠0) (D : d.v≠0) :
    Same (add (M a (inv b)) (neg (M c (inv d))))
      (M (add (M a d) (neg (M c b))) (inv (M b d))) := by
  have H : (M b d).v≠0 := Int.mul_ne_zero B D
  have P := RationalCancellationRead2330.quotientSame a b (M a d) (M b d) B H
    (by simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm])
  have Q := RationalCancellationRead2330.quotientSame c d (M c b) (M b d) D H
    (by simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm])
  exact same_trans (carryAdd P (negSame Q)) (subCommon ..)

/-- Exact first divided difference certificate, with no division by the
    displacement. It remains valid when x=y, provided the two deflated
    denominator samples are nonzero. -/
theorem exactChange (p q : Row) (l k : Nat) (x y : Value)
    (B : (suffix q k x y).v≠0) (D : (suffix q k x x).v≠0) :
    Same (add (quotient (suffix p l) (suffix q k) x y)
        (neg (quotient (suffix p l) (suffix q k) x x)))
      (M (disp x y) (quotient (cross p q l k) (stock q k) x y)) := by
  exact same_trans (difference _ _ _ _ B D)
    (same_trans (prod (exactCross p q l k x y) rfl)
      (by simp [quotient,stock,Same,RealLinear.mul,Int.mul_assoc]))

#print axioms exactChange
end CoefficientPole.SymbolicQuotientSecant0040
