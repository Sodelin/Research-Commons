import JointAffineMesh0300
set_option autoImplicit false
namespace CoefficientPole.AffineFamilySeparator0300
open ModulusZone (Value)
open RelationalTail (Family Sep Lower Upper)
open PolynomialAffineCompiler (affine)
open JointAffineMesh0300 (mapped)
open SignedOrderCore PairArithmetic
open EndpointMotion (add)
open RealLinear (mul)

theorem sep (r : Value) {s x y : Value} (S : 0<s.v) {j : Int} (H : Sep j x y) :
    Sep (j*s.d) (affine r s x) (affine r s y) := by
  unfold affine
  rw [Spike.Stack.symV r (RealLinear.mul x s),Spike.Stack.symV r (RealLinear.mul y s)]
  apply (FamilyFTC.shiftSep _ _ _ _).mpr
  have w : 0<j*(y.v*x.d-x.v*y.d) := tri (mulPos x.pos y.pos) H
  have z := rightScale w (show (1:Int)≤s.v from S)
  rw [Int.one_mul] at z
  have q := scale (mulPos s.pos s.pos) (tri H z)
  dsimp only [RelationalTail.Sep,RealLinear.mul]
  simp only [timesSub,subTimes,timesComm,slide,switch] at q ⊢
  exact q

theorem lower (r : Value) {s x : Value} (S : 0<s.v) {F : Family} (H : Lower F x) :
    Lower (mapped r s F) (affine r s x) := by
  obtain ⟨j,J,n,H⟩ := H
  refine ⟨j*s.d,mulPos J s.pos,n,fun z Z => ?_⟩
  obtain ⟨u,U,rfl⟩ := RepresentedAffinePoint.late.mp Z
  exact sep r S (H u U)

theorem upper (r : Value) {s x : Value} (S : 0<s.v) {F : Family} (H : Upper F x) :
    Upper (mapped r s F) (affine r s x) := by
  obtain ⟨j,J,n,H⟩ := H
  refine ⟨j*s.d,mulPos J s.pos,n,fun z Z => ?_⟩
  obtain ⟨u,U,rfl⟩ := RepresentedAffinePoint.late.mp Z
  exact sep r S (H u U)

theorem separated (r : Value) {s : Value} (S : 0<s.v) {U V : Family}
    (O : ∃ x, Upper U x ∧ Lower V x) :
    ∃ x, Upper (mapped r s U) x ∧ Lower (mapped r s V) x := by
  obtain ⟨x,X,Y⟩ := O
  exact ⟨affine r s x,upper r S X,lower r S Y⟩

#print axioms sep
#print axioms lower
#print axioms upper
#print axioms separated
end CoefficientPole.AffineFamilySeparator0300
