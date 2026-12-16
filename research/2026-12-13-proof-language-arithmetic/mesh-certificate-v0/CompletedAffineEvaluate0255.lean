import CompletedQuotientLocal0250
import RepresentedAffinePoint
set_option autoImplicit false
namespace CoefficientPole.CompletedAffineEvaluate0255
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Late Sep Lower Upper)
open MetricChart (Close)
open NamedContinuity (Center approximate)
open NamedGraph (constant Agree)
open WindowSlope (le)
open WindowOscillation (InWindow)
open CutAudit (lt)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (graph)
open NamedBivariatePolynomial0030 (evaluate)
open FiniteQuotientModulus (Control)
open SignedOrderCore (positive mulPos)

/-- If arbitrarily fine in-window representatives exist, there is no
    additional order condition to certify on a supplied Cauchy name. -/
theorem centerFromApprox {a b : Value} {F : Family} (S : Supply F) (C : Cauchy F)
    (R : ∀ k : Int, 0<k → ∃ t, InWindow t a b ∧ Close k F (constant t)) : Center a b F := by
  have sep {u v : Value} (uv : lt u v) : Sep (u.d*v.d) u v := by
    have P : 1≤v.v*u.d-u.v*v.d := (SignedOrderCore.gap _ _).mp uv
    have Q := Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt (mulPos u.pos v.pos))
    rw [Int.mul_one] at Q
    exact Q
  refine ⟨S,C,?_,?_⟩
  · intro u U
    have P := mulPos (positive 1) (mulPos u.pos a.pos)
    obtain ⟨t,T,i,I⟩ := R _ P
    refine ⟨_,P,i,fun x X => ?_⟩
    have A := I x t X ⟨i,Nat.le_refl _,rfl⟩
    exact (RelationalTail.split (CutMesh.right (mulPos u.pos a.pos) T.1 (sep U)) x).resolve_right A.1
  · intro u U
    have P := mulPos (positive 1) (mulPos b.pos u.pos)
    obtain ⟨t,T,i,I⟩ := R _ P
    refine ⟨_,P,i,fun x X => ?_⟩
    have A := I x t X ⟨i,Nat.le_refl _,rfl⟩
    exact (RelationalTail.split (CutMesh.left (mulPos b.pos u.pos) T.2 (sep U)) x).resolve_left A.2

/-- Affine approximation works for every signed scale, including zero. -/
theorem mapSample (r s : Value) {X : Family} {x : Value} {j : Int} (J : 0<j) :
    ∃ m : Nat, Close (Int.ofNat m+1) X (constant x) →
      Close j (graph r s X) (constant (affine r s x)) := by
  obtain ⟨m,M⟩ := RepresentedAffinePoint.modulus r s j J
  refine ⟨m,fun ⟨i,I⟩ => ⟨i,?_⟩⟩
  rintro _ _ U ⟨_,_,rfl⟩
  obtain ⟨u,U0,rfl⟩ := RepresentedAffinePoint.late.mp U
  exact M u x (I u x U0 ⟨i,Nat.le_refl _,rfl⟩)

theorem mapCenter (r s : Value) {a b c d : Value} {X : Family} (O : le a b) (HX : Center a b X)
    (B : ∀ x, InWindow x a b → InWindow (affine r s x) c d) : Center c d (graph r s X) := by
  obtain ⟨S,C⟩ := RepresentedAffinePoint.ready r s ⟨HX.1,HX.2.1⟩
  apply centerFromApprox S C
  intro j J
  -- Use one modulus independent of the sample.
  obtain ⟨m,M⟩ := RepresentedAffinePoint.modulus r s j J
  obtain ⟨x,XL,XU,i,I⟩ := approximate O HX (positive m)
  refine ⟨affine r s x,B x ⟨XL,XU⟩,i,?_⟩
  rintro _ _ U ⟨_,_,rfl⟩
  obtain ⟨u,U0,rfl⟩ := RepresentedAffinePoint.late.mp U
  exact M u x (I u x U0 ⟨i,Nat.le_refl _,rfl⟩)

/-- The pulled-back evaluator uses F after the same affine coordinate change
    in both slots. Its guards need not be reconstructed in the new coordinates. -/
theorem pullControl (r s : Value) {a b c d : Value} {F : Value → Value → Value}
    (C : Control F c d)
    (B : ∀ x, InWindow x a b → InWindow (affine r s x) c d) :
    Control (fun x y => F (affine r s x) (affine r s y)) a b := by
  obtain ⟨L,LP,LB⟩ := C.bound
  refine ⟨⟨L,LP,fun x y WX WY => LB _ _ (B x WX) (B y WY)⟩,?_⟩
  intro j J
  obtain ⟨m,M,T⟩ := C.near j J
  obtain ⟨n,N⟩ := RepresentedAffinePoint.modulus r s m M
  exact ⟨Int.ofNat n+1,Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le n) (by decide),fun x y u v WX WY WU WV X Y =>
    T _ _ _ _ (B x WX) (B y WY) (B u WU) (B v WV) (N _ _ X) (N _ _ Y)⟩

theorem agrees (r s : Value) {a b c d : Value} {F : Value → Value → Value} {X Y : Family}
    (O : le a b) (U : le c d) (HX : Center a b X) (HY : Center a b Y) (C : Control F c d)
    (B : ∀ x, InWindow x a b → InWindow (affine r s x) c d) :
    Agree (evaluate a b (fun x y => F (affine r s x) (affine r s y)) X Y)
      (evaluate c d F (graph r s X) (graph r s Y)) := by
  have P := (NamedBivariatePolynomial0030.completion (pullControl r s C B) O HX HY).2
  have Q := (NamedBivariatePolynomial0030.completion C U (mapCenter r s O HX B) (mapCenter r s O HY B)).2
  apply CofinalSameAgreement0215.agree P Q
  intro i
  obtain ⟨m,M⟩ := RepresentedAffinePoint.modulus r s (Int.ofNat i+1) (Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le i) (by decide))
  have K : Int.ofNat i+1≤Int.ofNat (max i m)+1 := Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_max_left ..)) _
  have L : Int.ofNat m+1≤Int.ofNat (max i m)+1 := Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_max_right ..)) _
  obtain ⟨x,XL,XU,CX⟩ := approximate O HX (positive (max i m))
  obtain ⟨y,YL,YU,CY⟩ := approximate O HY (positive (max i m))
  have mapped {Z : Family} {z : Value} (E : Close (Int.ofNat m+1) Z (constant z)) :
      Close (Int.ofNat i+1) (graph r s Z) (constant (affine r s z)) := by
    obtain ⟨h,H⟩ := E
    refine ⟨h,?_⟩
    rintro _ _ V ⟨_,_,rfl⟩
    obtain ⟨v,V0,rfl⟩ := RepresentedAffinePoint.late.mp V
    exact M v z (H v z V0 ⟨h,Nat.le_refl _,rfl⟩)
  exact ⟨_,_,⟨i,Nat.le_refl _,x,y,⟨XL,XU⟩,⟨YL,YU⟩,
    NamedContinuity.clip (positive i) K CX,NamedContinuity.clip (positive i) K CY,rfl⟩,
    ⟨i,Nat.le_refl _,_,_,B x ⟨XL,XU⟩,B y ⟨YL,YU⟩,
      mapped (NamedContinuity.clip (positive m) L CX),mapped (NamedContinuity.clip (positive m) L CY),rfl⟩,rfl⟩

#print axioms centerFromApprox
#print axioms mapSample
#print axioms mapCenter
#print axioms pullControl
#print axioms agrees
end CoefficientPole.CompletedAffineEvaluate0255
