import CompletedAffineEvaluate0255
import NamedQuotient
set_option autoImplicit false
namespace CoefficientPole.CompletedControlledMap0305
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Late)
open MetricChart (Close)
open NamedContinuity (Center approximate clip join)
open NamedGraph (constant Agree)
open WindowSlope (le)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open NamedQuotient (Controlled name)
open NamedBivariatePolynomial0030 (evaluate)
open FiniteQuotientModulus (Control)
open SignedOrderCore (positive mulPos oneRep)

private theorem constNear {j : Int} {x y : Value} (P : Close j (constant x) (constant y)) : Near j x y := by
  obtain ⟨i,I⟩ := P
  exact I x y ⟨i,Nat.le_refl _,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩

theorem ready {a b : Value} {f : Value → Value} {X : Family}
    (O : le a b) (H : Controlled f a b) (HX : Center a b X) :
    Supply (name a b f X) ∧ Cauchy (name a b f X) :=
  ⟨NamedQuotient.supply O HX f,NamedQuotient.cauchy H HX.1⟩

/-- A single rational tolerance maps all admissible sample coordinates,
    including boundary points. No rational inverse is required. -/
theorem mapSample {a b : Value} {f : Value → Value} {X : Family}
    (H : Controlled f a b) (SX : Supply X) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ x, InWindow x a b → Close m X (constant x) →
      Close j (name a b f X) (constant (f x)) := by
  obtain ⟨m,M,F⟩ := H.near j J
  have M2 := mulPos (positive 1) M
  obtain ⟨n,N⟩ := oneRep M2
  change 2*m = Int.ofNat n+1 at N
  refine ⟨2*m,M2,fun x WX CX => ⟨n,?_⟩⟩
  rintro _ _ ⟨i,I,u,WU,CU,rfl⟩ ⟨_,_,rfl⟩
  have P : 2*m≤Int.ofNat i+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr I) _
  have B := constNear (join SX (NamedContinuity.reverse (clip M2 P CU)) CX)
  exact F _ _ _ _ WU WU WX WX B B

theorem mapClose {a b : Value} {f : Value → Value} {X Y : Family}
    (H : Controlled f a b) (SX : Supply X) (SY : Supply Y) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧ (Close m X Y → Close j (name a b f X) (name a b f Y)) := by
  obtain ⟨m,M,F⟩ := H.near j J
  have M2 := mulPos (positive 1) M
  have M4 := mulPos (positive 1) M2
  obtain ⟨n,N⟩ := oneRep M4
  change 2*(2*m) = Int.ofNat n+1 at N
  refine ⟨2*(2*m),M4,fun XY => ⟨n,?_⟩⟩
  rintro _ _ ⟨i,I,u,WU,CU,rfl⟩ ⟨t,T,v,WV,CV,rfl⟩
  have P : 2*(2*m)≤Int.ofNat i+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr I) _
  have Q : 2*(2*m)≤Int.ofNat t+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr T) _
  have A := join SX (NamedContinuity.reverse (clip M4 P CU)) XY
  have K : 2*m≤2*(2*m) := by omega
  have B := constNear (join SY A (clip M2 (Int.le_trans K Q) CV))
  exact F _ _ _ _ WU WU WV WV B B

theorem mapCenter {a b c d : Value} {f : Value → Value} {X : Family}
    (O : le a b) (H : Controlled f a b) (HX : Center a b X)
    (B : ∀ x, InWindow x a b → InWindow (f x) c d) : Center c d (name a b f X) := by
  obtain ⟨S,C⟩ := ready O H HX
  apply CompletedAffineEvaluate0255.centerFromApprox S C
  intro j J
  obtain ⟨m,M,A⟩ := mapSample H HX.1 J
  obtain ⟨x,XL,XU,X⟩ := approximate O HX M
  exact ⟨_,B x ⟨XL,XU⟩,A x ⟨XL,XU⟩ X⟩

theorem pullControl {a b c d : Value} {f : Value → Value} {F : Value → Value → Value}
    (H : Controlled f a b) (C : Control F c d)
    (B : ∀ x, InWindow x a b → InWindow (f x) c d) :
    Control (fun x y => F (f x) (f y)) a b := by
  obtain ⟨L,LP,LB⟩ := C.bound
  refine ⟨⟨L,LP,fun x y WX WY => LB _ _ (B x WX) (B y WY)⟩,?_⟩
  intro j J
  obtain ⟨m,M,T⟩ := C.near j J
  obtain ⟨n,N,R⟩ := H.near m M
  refine ⟨n,N,fun x y u v WX WY WU WV X Y => ?_⟩
  exact T _ _ _ _ (B x WX) (B y WY) (B u WU) (B v WV)
    (R x x u u WX WX WU WU X X) (R y y v v WY WY WV WV Y Y)

theorem agrees {a b c d : Value} {f : Value → Value} {F : Value → Value → Value} {X Y : Family}
    (O : le a b) (U : le c d) (HX : Center a b X) (HY : Center a b Y)
    (H : Controlled f a b) (C : Control F c d)
    (B : ∀ x, InWindow x a b → InWindow (f x) c d) :
    Agree (evaluate a b (fun x y => F (f x) (f y)) X Y)
      (evaluate c d F (name a b f X) (name a b f Y)) := by
  have P := (NamedBivariatePolynomial0030.completion (pullControl H C B) O HX HY).2
  have Q := (NamedBivariatePolynomial0030.completion C U (mapCenter O H HX B) (mapCenter O H HY B)).2
  apply CofinalSameAgreement0215.agree P Q
  intro i
  have I := positive i
  obtain ⟨n,N,RX⟩ := mapSample H HX.1 I
  obtain ⟨m,M,RY⟩ := mapSample H HY.1 I
  have E : 0<max (Int.ofNat i+1) (max n m) := Int.lt_of_lt_of_le I (Int.le_max_left ..)
  have IA : Int.ofNat i+1≤max (Int.ofNat i+1) (max n m) := Int.le_max_left ..
  have NA : n≤max (Int.ofNat i+1) (max n m) := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have MA : m≤max (Int.ofNat i+1) (max n m) := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  obtain ⟨x,XL,XU,CX⟩ := approximate O HX E
  obtain ⟨y,YL,YU,CY⟩ := approximate O HY E
  exact ⟨_,_,⟨i,Nat.le_refl _,x,y,⟨XL,XU⟩,⟨YL,YU⟩,clip I IA CX,clip I IA CY,rfl⟩,
    ⟨i,Nat.le_refl _,_,_,B x ⟨XL,XU⟩,B y ⟨YL,YU⟩,
      RX x ⟨XL,XU⟩ (clip N NA CX),RY y ⟨YL,YU⟩ (clip M MA CY),rfl⟩,rfl⟩

#print axioms ready
#print axioms mapSample
#print axioms mapClose
#print axioms mapCenter
#print axioms pullControl
#print axioms agrees
end CoefficientPole.CompletedControlledMap0305
