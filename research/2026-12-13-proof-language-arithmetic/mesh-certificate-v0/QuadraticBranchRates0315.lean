import QuadraticVertexForm0315
set_option autoImplicit false
namespace CoefficientPole.QuadraticBranchRates0315
open ModulusZone (Value)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same same_trans)
open GaugeReplay (carryAdd carrySep)
open CubicTiltFTC (prod)
open QuadraticChange0305 (change)
open QuadraticCriticalSplit0315 (critical)
open QuadraticVertexForm0315 (vertex shifted)
open PolynomialAffineCompiler (affine)
open WindowSlope (le)
open RelationalTail (Sep)
open MovingWindow (atom)
open SquareTaggedTransport (sq)
local notation "M" => RealLinear.mul

private theorem rightNonnegative {x z : Value} (X : le z x) : le (atom 0) (shifted z x) := by
  change 0*(shifted z x).d ≤ (x.v*z.d+(-z.v)*x.d)*1
  rw [Int.zero_mul,Int.mul_one,Int.neg_mul,←Int.sub_eq_add_neg]
  exact Int.sub_nonneg_of_le X

private theorem leftNonnegative {x z : Value} (X : le x z) : le (atom 0) (neg (shifted z x)) := by
  change 0*(shifted z x).d ≤ -(x.v*z.d+(-z.v)*x.d)*1
  rw [Int.zero_mul,Int.mul_one,Int.neg_mul,←Int.sub_eq_add_neg,Int.neg_sub]
  exact Int.sub_nonneg_of_le X

private theorem squareNeg (x : Value) : Same (sq (neg x)) (sq x) := by
  simp only [Same,SquareTaggedTransport.sq,RealLinear.mul,neg,Int.mul_neg,Int.neg_mul,Int.neg_neg]

private theorem negativeAffine (r : Value) {c x y : Value} {j : Int}
    (C : c.v<0) (H : Sep j x y) : Sep (j*c.d) (affine r c y) (affine r c x) := by
  have P : 0<(neg c).v := by change 0< -c.v; omega
  have Q := AffineFamilySeparator0300.sep r P H
  have swap (u : Value) : M u (neg c)=neg (M u c) := by
    unfold RealLinear.mul neg
    simp only [Int.mul_neg]
  unfold affine at Q ⊢
  rw [swap,swap,Spike.Stack.symV r (neg (M x c)),Spike.Stack.symV r (neg (M y c))] at Q
  have W := OrientedCut.reflected.mp ((FamilyFTC.shiftSep _ _ _ _).mp Q)
  rw [Spike.Stack.symV r (M y c),Spike.Stack.symV r (M x c)]
  exact (FamilyFTC.shiftSep _ _ _ _).mpr W

private theorem rightSquare {z x y : Value} {j : Int}
    (J : 0<j) (X : le z x) (T : Sep j x y) :
    Sep (j*j) (sq (shifted z x)) (sq (shifted z y)) :=
  ZeroSquareBiModulus.inverse_quadratic J (rightNonnegative X) ((FamilyFTC.shiftSep _ _ _ _).mpr T)

private theorem leftSquare {z x y : Value} {j : Int}
    (J : 0<j) (Y : le y z) (T : Sep j x y) :
    Sep (j*j) (sq (shifted z y)) (sq (shifted z x)) := by
  have P : Sep j (shifted z x) (shifted z y) := (FamilyFTC.shiftSep _ _ _ _).mpr T
  have Q := ZeroSquareBiModulus.inverse_quadratic J (leftNonnegative Y) (OrientedCut.reflected.mpr P)
  exact carrySep (squareNeg _) (squareNeg _) Q

theorem decreasingRight (r s c : Value) (C : c.v<0) {x y : Value} {j : Int}
    (J : 0<j) (X : le (critical s c) x) (T : Sep j x y) :
    Sep ((j*j)*c.d) (change r s c y) (change r s c x) := by
  have H := negativeAffine (change r s c (critical s c)) C (rightSquare J X T)
  exact carrySep (vertex r s c y (Int.ne_of_lt C)).symm (vertex r s c x (Int.ne_of_lt C)).symm H

theorem decreasingLeft (r s c : Value) (C : 0<c.v) {x y : Value} {j : Int}
    (J : 0<j) (Y : le y (critical s c)) (T : Sep j x y) :
    Sep ((j*j)*c.d) (change r s c y) (change r s c x) := by
  have H := AffineFamilySeparator0300.sep (change r s c (critical s c)) C (leftSquare J Y T)
  exact carrySep (vertex r s c y (Int.ne_of_gt C)).symm (vertex r s c x (Int.ne_of_gt C)).symm H

theorem increasingLeft (r s c : Value) (C : c.v<0) {x y : Value} {j : Int}
    (J : 0<j) (Y : le y (critical s c)) (T : Sep j x y) :
    Sep ((j*j)*c.d) (change r s c x) (change r s c y) := by
  have H := negativeAffine (change r s c (critical s c)) C (leftSquare J Y T)
  exact carrySep (vertex r s c x (Int.ne_of_lt C)).symm (vertex r s c y (Int.ne_of_lt C)).symm H

#print axioms decreasingRight
#print axioms decreasingLeft
#print axioms increasingLeft
end CoefficientPole.QuadraticBranchRates0315
