import TaylorJetDerivative0150
set_option autoImplicit false
namespace CoefficientPole.DifferentiatedResidualTransfer0150
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalShiftFactor0000 (power)
local notation "M" => RealLinear.mul

private theorem negCongr {x y : Value} (E : Same x y) : Same (neg x) (neg y) := by
  change -x.v*y.d = -y.v*x.d
  rw [Int.neg_mul,Int.neg_mul,E]

private theorem dist (a b c : Value) :
    Same (M a (add b c)) (add (M a b) (M a c)) := by
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem clear4 (a b c d : Value) :
    Same (add (add (add a b) (neg (add c d))) (neg (add a (neg c)))) (add b (neg d)) := by
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,
    Int.mul_neg,Int.neg_mul,Int.neg_add,Int.neg_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem swap (a b : Value) : Same (M a b) (M b a) := by
  simp only [Same,RealLinear.mul,Int.mul_comm]

private theorem clearAlg (a b a' b' h u t r : Value) :
    Same
    (add (add (M b (add a' (M u t))) (neg (M b' (add a (M (M h u) r)))))
      (neg (add (M a' b) (neg (M a b')))))
    (M u (add (M b t) (neg (M (M h r) b')))) := by
  refine same_trans
    (carryAdd (carryAdd (same_trans (dist ..) (carryAdd (swap b a') rfl))
      (negCongr (same_trans (dist ..) (carryAdd (swap b' a) rfl)))) rfl) ?_
  refine same_trans (clear4 ..) (same_trans (carryAdd ?_ ?_) (dist ..).symm)
  · simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  · simp only [Same,RealLinear.mul,neg,Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

/-- This algebraic bridge does not prove that a chosen derivative supplies D.
    It states exactly what follows from that explicit first-order certificate. -/
theorem transfer
    (a b s a' b' s' h r r' : Value) (m : Nat)
    (V : Same (M b s) (add a (M (power h (m+1)) r)))
    (D : Same (add (M b s') (M b' s))
      (add a' (M (power h m) (add (M (atom (Int.ofNat (m+1))) r) (M h r'))))) :
    Same (add (M (M b b) s') (neg (add (M a' b) (neg (M a b')))))
      (M (power h m) (add (M b (add (M (atom (Int.ofNat (m+1))) r) (M h r')))
        (neg (M (M h r) b')))) := by
  let u := power h m
  let t := add (M (atom (Int.ofNat (m+1))) r) (M h r')
  change Same (M b s) (add a (M (M h u) r)) at V
  change Same (add (M b s') (M b' s)) (add a' (M u t)) at D
  have T := carryAdd (prod (x:=b) rfl D) (negCongr (prod (x:=b') rfl V))
  have C
      : Same (add (M b (add (M b s') (M b' s))) (neg (M b' (M b s))))
          (M (M b b) s') := by
    simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,
      Int.mul_neg,Int.neg_mul,Int.neg_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  refine same_trans (carryAdd C.symm rfl) (same_trans (carryAdd T rfl) ?_)
  exact clearAlg ..

#print axioms transfer
end CoefficientPole.DifferentiatedResidualTransfer0150
