import QuadraticCriticalSplit0315
import ZeroSquareBiModulus
import AffineFamilySeparator0300
set_option autoImplicit false
namespace CoefficientPole.QuadraticVertexForm0315
open ModulusZone (Value)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans)
open GaugeReplay (carryAdd carryArea carrySep carryLe)
open CubicTiltFTC (prod)
open QuadraticChange0305 (change)
open QuadraticCriticalSplit0315 (critical secantCentered)
open PolynomialAffineCompiler (affine)
open WindowSlope (area le)
open RelationalTail (Sep)
open MovingWindow (atom)
open SquareTaggedTransport (sq)
local notation "M" => RealLinear.mul

def shifted (z x : Value) : Value := add x (neg z)

theorem vertex (r s c x : Value) (C : c.v≠0) :
    Same (change r s c x) (affine (change r s c (critical s c)) c (sq (shifted (critical s c) x))) := by
  let z := critical s c
  let d := shifted z x
  let A := change r s c z
  let B := change r s c x
  have K : Same (add (add z x) (neg (add z z))) d := by
    simp only [d,shifted,Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,
      Int.neg_mul,Int.mul_neg,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
    omega
  have E := carryArea (show Same z z from rfl) (show Same x x from rfl)
    (same_trans (secantCentered s c z x C) (prod K (show Same c c from rfl)))
  have R : Same (area z x (M d c)) (M (sq d) c) := by
    simp only [d,shifted,Same,area,AdjacentSplice.delta,SquareTaggedTransport.sq,RealLinear.mul,add,
      AdjacentSplice.plus,neg,Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
    omega
  have V : Same (add A (add B (neg A))) B := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.neg_mul,
      Int.mul_neg,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
    omega
  exact (same_trans
    (carryAdd (show Same A A from rfl)
      (same_trans R.symm (same_trans E.symm (QuadraticChange0305.exact r s c z x)))) V).symm

private theorem shiftedNonnegative {x z : Value} (X : le z x) : le (atom 0) (shifted z x) := by
  change 0* (shifted z x).d ≤ (x.v*z.d+(-z.v)*x.d)*1
  rw [Int.zero_mul,Int.mul_one,Int.neg_mul,←Int.sub_eq_add_neg]
  exact Int.sub_nonneg_of_le X

/-- At the critical point the linear inverse bound need not exist, but
    this quadratic separation bound includes the critical endpoint. -/
theorem increasingRight (r s c : Value) (C : 0<c.v) {x y : Value} {j : Int}
    (J : 0<j) (X : le (critical s c) x) (T : Sep j x y) :
    Sep ((j*j)*c.d) (change r s c x) (change r s c y) := by
  let z := critical s c
  have P : Sep j (shifted z x) (shifted z y) := (FamilyFTC.shiftSep _ _ _ _).mpr T
  have Q := ZeroSquareBiModulus.inverse_quadratic J (shiftedNonnegative X) P
  have H := AffineFamilySeparator0300.sep (change r s c z) C Q
  exact carrySep (vertex r s c x (Int.ne_of_gt C)).symm (vertex r s c y (Int.ne_of_gt C)).symm H

#print axioms vertex
#print axioms increasingRight
end CoefficientPole.QuadraticVertexForm0315
