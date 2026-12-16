import ReciprocalOrder0330
set_option autoImplicit false
namespace CoefficientPole.CompletedReciprocalChart0330
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open RationalProgram (inv)
open NamedQuotient (name)
open NamedContinuity (Center approximate clip reverse join)
open NamedGraph (Agree constant)
open RelationalTail (Family)
open MetricChart (Close)
open ReciprocalOrder0330 (antitone control pointPositive invPositive imageWindow involution)
open CompletedControlledMap0305 (mapCenter mapSample ready)

theorem reversed {a b : Value} (A : 0<a.v) (O : le a b) :
    le (inv b) (inv a) :=
  antitone A a b ⟨SignedOrderCore.refl _,O⟩ ⟨O,SignedOrderCore.refl _⟩ O

theorem center {a b : Value} {X : Family} (A : 0<a.v) (O : le a b)
    (HX : Center a b X) : Center (inv b) (inv a) (name a b inv X) :=
  mapCenter O (control A) HX (fun _ => imageWindow A O)

theorem twiceClose {a b : Value} {X : Family} (A : 0<a.v) (O : le a b)
    (HX : Center a b X) {j : Int} (J : 0<j) :
    Close j (name (inv b) (inv a) inv (name a b inv X)) X := by
  have J2 := Int.mul_pos (show (0:Int)<2 by decide) J
  have HY := center A O HX
  have A' := invPositive (pointPositive A O)
  obtain ⟨m,MP,F⟩ := mapSample (control A') HY.1 J2
  obtain ⟨n,NP,G⟩ := mapSample (control A) HX.1 MP
  have L := Int.le_max_left n (2*j)
  have R := Int.le_max_right n (2*j)
  obtain ⟨x,XL,XU,CX⟩ := approximate O HX (Int.lt_of_lt_of_le NP L)
  have W := imageWindow A O ⟨XL,XU⟩
  have Q := F (inv x) W (G x ⟨XL,XU⟩ (clip NP L CX))
  rw [involution (pointPositive A XL)] at Q
  exact join (Y:=constant x) (fun i => ⟨x,i,Nat.le_refl _,rfl⟩) Q (reverse (clip J2 R CX))

theorem twice {a b : Value} {X : Family} (A : 0<a.v) (O : le a b)
    (HX : Center a b X) :
    Agree (name (inv b) (inv a) inv (name a b inv X)) X := by
  constructor <;> intro j J <;> obtain ⟨i,I⟩ := twiceClose A O HX J
  · exact ⟨i,fun x y X Y => (I x y X Y).2⟩
  · exact ⟨i,fun y x Y X => (I x y X Y).1⟩

#print axioms center
#print axioms twiceClose
#print axioms twice
end CoefficientPole.CompletedReciprocalChart0330
