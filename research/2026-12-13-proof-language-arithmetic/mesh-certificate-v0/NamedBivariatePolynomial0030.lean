import FixedPoleReading0025
import NamedLeadingTail0015
set_option autoImplicit false
namespace CoefficientPole.NamedBivariatePolynomial0030
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Late)
open NamedGraph (constant Agree)
open NamedContinuity (Center approximate clip reverse join close_of_agree)
open MetricChart (Close)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open FiniteQuotientModulus (Control)
open SignedOrderCore (positive mulPos oneRep)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedLeadingBivariate0010 (suffix suffixControl)
open AdjacentSplice (Same)
variable {a b : Value} {X X' Y Y' : Family} {F : Value → Value → Value}

def evaluate (a b : Value) (F : Value → Value → Value) (X Y : Family) : Family :=
  fun i v => ∃ x y, InWindow x a b ∧ InWindow y a b ∧
    Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) Y (constant y) ∧ v=F x y

theorem supply (O : WindowSlope.le a b) (HX : Center a b X) (HY : Center a b Y) :
    Supply (evaluate a b F X Y) := by
  intro i
  obtain ⟨x,XL,XU,XH⟩ := approximate O HX (positive i)
  obtain ⟨y,YL,YU,YH⟩ := approximate O HY (positive i)
  exact ⟨F x y,i,Nat.le_refl _,x,y,⟨XL,XU⟩,⟨YL,YU⟩,XH,YH,rfl⟩

private theorem samplesNear {x y : Value} {m : Int} (P : 0<m)
    (S : Supply X) (T : Supply X') (A : Agree X X')
    (p : Close (2*(2*m)) X (constant x)) (q : Close (2*(2*m)) X' (constant y)) :
    Near m x y := by
  have P2 : 0<2*m := mulPos (positive 1) P
  have P4 : 0<2*(2*m) := mulPos (positive 1) P2
  have R := join T (close_of_agree A P4) q
  have K := join S (reverse (clip P2 (by omega : 2*m≤2*(2*m)) p)) R
  obtain ⟨i,I⟩ := K
  exact I x y ⟨i,Nat.le_refl _,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩

theorem transport (C : Control F a b)
    (SX : Supply X) (SX' : Supply X') (SY : Supply Y) (SY' : Supply Y')
    (AX : Agree X X') (AY : Agree Y Y') :
    Below (evaluate a b F X Y) (evaluate a b F X' Y') := by
  intro j J
  obtain ⟨m,P,U⟩ := C.near j J
  have W : 0<2*(2*m) := mulPos (positive 1) (mulPos (positive 1) P)
  obtain ⟨i,I⟩ := oneRep W
  change 2*(2*m)=Int.ofNat i+1 at I
  refine ⟨i,?_⟩
  rintro _ _ ⟨r,R,x,y,Wx,Wy,Cx,Cy,rfl⟩ ⟨s,S,u,v,Wu,Wv,Cu,Cv,rfl⟩
  have R' : 2*(2*m) ≤ Int.ofNat r+1 := by rw [I]; exact Int.add_le_add_right (Int.ofNat_le.mpr R) _
  have S' : 2*(2*m) ≤ Int.ofNat s+1 := by rw [I]; exact Int.add_le_add_right (Int.ofNat_le.mpr S) _
  exact (U x y u v Wx Wy Wu Wv
    (samplesNear P SX SX' AX (clip W R' Cx) (clip W S' Cu))
    (samplesNear P SY SY' AY (clip W R' Cy) (clip W S' Cv))).2

theorem congr (C : Control F a b)
    (SX : Supply X) (SX' : Supply X') (SY : Supply Y) (SY' : Supply Y')
    (AX : Agree X X') (AY : Agree Y Y') :
    Agree (evaluate a b F X Y) (evaluate a b F X' Y') :=
  ⟨transport C SX SX' SY SY' AX AY,
   transport C SX' SX SY' SY ⟨AX.2,AX.1⟩ ⟨AY.2,AY.1⟩⟩

theorem completion (C : Control F a b) (O : WindowSlope.le a b)
    (HX : Center a b X) (HY : Center a b Y) :
    Supply (evaluate a b F X Y) ∧ Cauchy (evaluate a b F X Y) :=
  ⟨supply O HX HY,transport C HX.1 HX.1 HY.1 HY.1 ⟨HX.2.1,HX.2.1⟩ ⟨HY.2.1,HY.2.1⟩⟩

theorem suffixCompletion (p : Row) (k : Nat) (O : WindowSlope.le a b)
    (HX : Center a b X) (HY : Center a b Y) :
    Supply (evaluate a b (suffix p k) X Y) ∧ Cauchy (evaluate a b (suffix p k) X Y) :=
  completion (suffixControl p k) O HX HY

/-- Independent witnesses for the same center agree with the actual
    rational-stocked coefficient row evaluation. -/
theorem diagonal (p : Row) (k : Nat) (O : WindowSlope.le a b) (H : Center a b X) :
    Agree (evaluate a b (suffix p k) X X)
      (NamedQuotient.name a b (read (stockSlot p k)) X) := by
  have P (x : Value) : Same (suffix p k x x) (read (stockSlot p k) x) :=
    AdjacentSplice.same_trans (NamedLeadingBivariate0010.diagonal p k x)
      (MasonGuardPacket.readPacket (stockSlot p k) x)
  have C := (suffixCompletion p k O H H).2
  constructor
  · intro j J
    obtain ⟨i,I⟩ := C j J
    refine ⟨i,?_⟩
    rintro u _ U ⟨s,S,x,Wx,Cx,rfl⟩ E
    exact I u _ U ⟨s,S,x,x,Wx,Wx,Cx,Cx,rfl⟩ (GaugeReplay.carrySep (P x).symm rfl E)
  · intro j J
    obtain ⟨i,I⟩ := C j J
    refine ⟨i,?_⟩
    rintro _ u ⟨s,S,x,Wx,Cx,rfl⟩ U E
    exact I _ u ⟨s,S,x,x,Wx,Wx,Cx,Cx,rfl⟩ U (GaugeReplay.carrySep rfl (P x).symm E)

#print axioms completion
#print axioms congr
#print axioms suffixCompletion
#print axioms diagonal
end CoefficientPole.NamedBivariatePolynomial0030
