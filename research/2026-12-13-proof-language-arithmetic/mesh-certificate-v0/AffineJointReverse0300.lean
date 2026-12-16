import AffineBlockTransport0255
import CompletedAffineEvaluate0255
import ParametricMesh0230
set_option autoImplicit false
namespace CoefficientPole.AffineJointReverse0300
open ModulusZone (Value)
open RationalDensity (Graph)
open RelationalTail (Family Late Upper Lower)
open NamedGraph (constant)
open NamedContinuity (clip)
open MetricChart (Close)
open SignedOrderCore (positive oneRep)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (graph bounds_neg late)
open AffineTaggedTransport (Matches)
open ParametricMesh0230 (jointRead)
open OrientedCut (neg reverse)
open AdjacentSplice (Same)

/-- One precision works for all independently read inputs; a negative slope
    reverses the rational mesh and the sign of its accumulated readout. -/
theorem tracks (H G : Value → Graph) (r s : Value) {a b : Value} {X U V : Family}
    (S : s.v<0) (Mch : ∀ x, Matches r s (H x) (G (affine r s x))) :
    ∀ j : Nat, ∃ d : Nat, ∀ z, Late (jointRead H a b X U V) d z →
      ∃ w, Late (reverse (jointRead G (affine r s b) (affine r s a)
        (graph r s X) (graph r s V) (graph r s U))) j w ∧ Same z w := by
  intro j
  obtain ⟨i,I,F⟩ := AffineBlockTransport0255.fineUniform s (Int.ofNat j+1) (Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide))
  obtain ⟨n,N⟩ := oneRep I
  change i=Int.ofNat n+1 at N
  obtain ⟨m,M⟩ := RepresentedAffinePoint.modulus r s (Int.ofNat j+1) (Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide))
  let d := max n m
  have NM : n≤d := Nat.le_max_left ..
  have MM : m≤d := Nat.le_max_right ..
  have incl {i k : Nat} (e : i≤k) : Int.ofNat i + 1 ≤ Int.ofNat k + 1 :=
    Int.add_le_add_right (Int.ofNat_le.mpr e) _
  have map {Z : Family} {u : Value} (Q : Close (Int.ofNat d+1) Z (constant u)) :
      Close (Int.ofNat j+1) (graph r s Z) (constant (affine r s u)) := by
    obtain ⟨k,K⟩ := clip (positive m) (incl MM) Q
    refine ⟨k,?_⟩
    rintro _ _ P ⟨_,_,rfl⟩
    obtain ⟨v,L,rfl⟩ := RepresentedAffinePoint.late.mp P
    exact M v u (K v u L ⟨k,Nat.le_refl _,rfl⟩)
  refine ⟨d,fun z Z => ?_⟩
  obtain ⟨x,u,v,WX,WU,WV,CX,CU,CV,UV,B⟩ := (ParametricMesh0230.late H).mp Z
  have B' := FreeReflection.weaken I (N ▸ incl NM) B
  obtain ⟨w,W,E⟩ := AffineBlockTransport0255.pushReverse (Mch x) S I (F r) B'
  exact ⟨neg w,OrientedCut.late.mpr ⟨w,⟨j,Nat.le_refl _,affine r s x,affine r s v,affine r s u,
    bounds_neg S WX.1 WX.2,bounds_neg S WV.1 WV.2,bounds_neg S WU.1 WU.2,map CX,map CV,map CU,
    PolynomialPointSubstitution.rational_neg UV S,W⟩,rfl⟩,E⟩

private theorem reverseSep (r s : Value) {x y : Value} {j : Int} (S : s.v<0)
    (P : RelationalTail.Sep j x y) :
    RelationalTail.Sep (j*s.d) (affine r s y) (affine r s x) := by
  let D := r.d*r.d*(s.d*s.d)
  change x.d*y.d ≤ j*(y.v*x.d-x.v*y.d) at P
  have A := Int.mul_le_mul_of_nonneg_left P
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos r.pos r.pos) (Int.mul_pos s.pos s.pos)))
  change D*(x.d*y.d) ≤ D*(j*(y.v*x.d-x.v*y.d)) at A
  have B : 0 ≤ D*(j*(y.v*x.d-x.v*y.d)) :=
    Int.le_trans (Int.mul_nonneg
      (Int.le_of_lt (Int.mul_pos (Int.mul_pos r.pos r.pos) (Int.mul_pos s.pos s.pos)))
      (Int.le_of_lt (Int.mul_pos x.pos y.pos))) A
  have E : (affine r s y).d*(affine r s x).d = D*(x.d*y.d) := by
    simp only [affine,EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,D]
    ac_rfl
  have F : (j*s.d)*((affine r s x).v*(affine r s y).d-(affine r s y).v*(affine r s x).d) =
      (D*(j*(y.v*x.d-x.v*y.d)))*(-s.v) := by
    simp only [affine,EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,D,
      Int.mul_sub,Int.sub_mul,Int.mul_add,Int.add_mul,Int.mul_neg,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  unfold RelationalTail.Sep
  rw [E,F]
  have C := Int.mul_le_mul_of_nonneg_left (show 1 ≤ -s.v by omega) B
  exact Int.le_trans A (by simpa only [Int.mul_one] using C)

theorem upperToLower (r s : Value) {F : Family} {u : Value} (S : s.v<0) (H : Upper F u) :
    Lower (graph r s F) (affine r s u) := by
  obtain ⟨j,J,n,N⟩ := H
  refine ⟨j*s.d,Int.mul_pos J s.pos,n,fun w W => ?_⟩
  obtain ⟨v,V,rfl⟩ := RepresentedAffinePoint.late.mp W
  exact reverseSep r s S (N v V)

theorem lowerToUpper (r s : Value) {F : Family} {u : Value} (S : s.v<0) (H : Lower F u) :
    Upper (graph r s F) (affine r s u) := by
  obtain ⟨j,J,n,N⟩ := H
  refine ⟨j*s.d,Int.mul_pos J s.pos,n,fun w W => ?_⟩
  obtain ⟨v,V,rfl⟩ := RepresentedAffinePoint.late.mp W
  exact reverseSep r s S (N v V)

#print axioms tracks
#print axioms upperToLower
#print axioms lowerToUpper
end CoefficientPole.AffineJointReverse0300
