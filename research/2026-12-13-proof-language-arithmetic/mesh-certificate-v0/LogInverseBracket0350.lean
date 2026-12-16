import LogInverseRounded0340
import LogInverseGlobalTests0340
import ConverseAffineIntegrability
set_option autoImplicit false
namespace CoefficientPole.LogInverseBracket0350
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt)
open WindowSlope (le)
open WindowOscillation (InWindow)
open RelationalTail (Lower Upper)
open AdjacentSplice (Same)
open LogPositivity0335 (interval)
open SignedOrderCore (weak refl)
open NamedGraph (Agree)
open CutHost (Point less rat)

def BelowHeight (h x : Value) := Upper (interval (atom 1) x) h
def AboveHeight (h x : Value) := Lower (interval (atom 1) x) h

structure Bracket (h l r : Value) : Prop where
  start : lt (atom 1) l
  ordered : lt l r
  below : BelowHeight h l
  above : AboveHeight h r

def L (h l r x : Value) : Prop := lt x l ∨ InWindow x l r ∧ BelowHeight h x
def U (h l r x : Value) : Prop := lt r x ∨ InWindow x l r ∧ AboveHeight h x

theorem aMem {h l r : Value} (B : Bracket h l r) : L h l r l :=
  .inr ⟨⟨refl _,weak B.ordered⟩,B.below⟩

theorem bMem {h l r : Value} (B : Bracket h l r) : U h l r r :=
  .inr ⟨⟨weak B.ordered,refl _⟩,B.above⟩

theorem inputAboveOne {h l r x : Value} (B : Bracket h l r) (W : InWindow x l r) : lt (atom 1) x :=
  TubePatch.smaller B.start W.1

theorem alias {x y : Value} (X : lt (atom 1) x) (E : Same x y) :
    Agree (interval (atom 1) y) (interval (atom 1) x) := by
  have I := ReciprocalIntegrable0335.integrable (by decide : 0<(atom 1).v) X
  exact (ConverseAffineIntegrability.endpoint_recode rfl E I).2

theorem heightAlias {x y h : Value} (X : lt (atom 1) x) (E : Same x y) :
    (AboveHeight h y ↔ AboveHeight h x) ∧ (BelowHeight h y ↔ BelowHeight h x) := by
  have O := GaugeReplay.carryLt rfl E X
  have A := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) O
  have B := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) X
  exact FixedSorted.both A.1 B.1 (alias X E) h

theorem disjoint {h x : Value} (X : lt (atom 1) x) (A : BelowHeight h x)
    (B : AboveHeight h x) : False :=
  RelationalTail.disjoint (ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) X).1 B A

theorem apart {h l r : Value} (B : Bracket h l r) (x : Value) (A : L h l r x) (D : U h l r x) : False := by
  rcases A with A|⟨X,A⟩
  · rcases D with D|⟨X,_⟩
    · exact Int.not_le_of_gt D (weak (TubePatch.smaller A (weak B.ordered)))
    · exact Int.not_le_of_gt A X.1
  · rcases D with D|⟨_,D⟩
    · exact Int.not_le_of_gt D X.2
    · exact disjoint (inputAboveOne B X) A D

theorem located {h l r : Value} (B : Bracket h l r) (x y : Value) (XY : lt x y) :
    L h l r x ∨ U h l r y := by
  by_cases XL : lt x l
  · exact .inl (.inl XL)
  by_cases RY : lt r y
  · exact .inr (.inl RY)
  have LX : le l x := Int.le_of_not_gt XL
  have YR : le y r := Int.le_of_not_gt RY
  have X : InWindow x l r := ⟨LX,FamilyFTC.trans (weak XY) YR⟩
  have Y : InWindow y l r := ⟨FamilyFTC.trans LX (weak XY),YR⟩
  exact (LogLocatedHeight0335.locate (h:=h) (inputAboveOne B X) XY).imp
    (fun P => .inr ⟨X,P⟩) (fun P => .inr ⟨Y,P⟩)

theorem roundedL {h l r : Value} (B : Bracket h l r) (x : Value) (X : L h l r x) :
    ∃ y, lt x y ∧ L h l r y := by
  rcases X with X|⟨W,F⟩
  · exact ⟨l,X,aMem B⟩
  have X1 := inputAboveOne B W
  have R1 := TubePatch.smaller B.start (weak B.ordered)
  have E : lt x r := Int.lt_of_not_ge (fun V =>
    let Q : Same x r := Int.le_antisymm W.2 V
    disjoint X1 F ((heightAlias R1 Q.symm).1.mpr B.above))
  obtain ⟨y,XY,YR,H⟩ := LogInverseRounded0340.extendAbove X1 E F
  exact ⟨y,XY,.inr ⟨⟨FamilyFTC.trans W.1 (weak XY),YR⟩,H⟩⟩

theorem roundedU {h l r : Value} (B : Bracket h l r) (x : Value) (X : U h l r x) :
    ∃ y, lt y x ∧ U h l r y := by
  rcases X with X|⟨W,F⟩
  · exact ⟨r,X,bMem B⟩
  have X1 := inputAboveOne B W
  have E : lt l x := Int.lt_of_not_ge (fun V =>
    let Q : Same x l := Int.le_antisymm V W.1
    disjoint X1 ((heightAlias B.start Q.symm).2.mpr B.below) F)
  obtain ⟨y,LY,YX,H⟩ := LogInverseRounded0340.extendBelow B.start E F
  exact ⟨y,YX,.inr ⟨⟨LY,FamilyFTC.trans (weak YX) W.2⟩,H⟩⟩

/-- The inverse at a rational height is a concrete Dedekind point. The
    finite input bracket is a certificate of existence, not part of the
    inverse's rational comparison semantics. -/
def point {h l r : Value} (B : Bracket h l r) : Point :=
  ⟨L h l r,U h l r,⟨apart B,located B,roundedL B,roundedU B⟩,⟨l,aMem B⟩,⟨r,bMem B⟩⟩

theorem bounded {h l r : Value} (B : Bracket h l r) :
    less (rat l) (point B) ∧ less (point B) (rat r) :=
  ⟨CutHost.left.mpr (aMem B),CutHost.right.mpr (bMem B)⟩

theorem allL {h l r x : Value} (B : Bracket h l r) (X : lt (atom 1) x) :
    L h l r x ↔ BelowHeight h x := by
  constructor
  · rintro (F|⟨_,F⟩)
    · exact LogInverseGlobalTests0340.upperBack X F B.below
    · exact F
  · intro H
    by_cases XL : lt x l
    · exact .inl XL
    have LX : le l x := Int.le_of_not_gt XL
    by_cases RX : lt r x
    · have R := TubePatch.smaller B.start (weak B.ordered)
      exact (disjoint X H (LogInverseGlobalTests0340.lowerForward R RX B.above)).elim
    · exact .inr ⟨⟨LX,Int.le_of_not_gt RX⟩,H⟩

theorem allU {h l r x : Value} (B : Bracket h l r) (X : lt (atom 1) x) :
    U h l r x ↔ AboveHeight h x := by
  constructor
  · rintro (F|⟨_,F⟩)
    · exact LogInverseGlobalTests0340.lowerForward (TubePatch.smaller B.start (weak B.ordered)) F B.above
    · exact F
  · intro H
    by_cases RX : lt r x
    · exact .inl RX
    have XR : le x r := Int.le_of_not_gt RX
    by_cases XL : lt x l
    · exact (disjoint X (LogInverseGlobalTests0340.upperBack X XL B.below) H).elim
    · exact .inr ⟨⟨Int.le_of_not_gt XL,XR⟩,H⟩

theorem rationalBelow {h l r x : Value} (B : Bracket h l r) (X : lt (atom 1) x) :
    less (rat x) (point B) ↔ BelowHeight h x := CutHost.left.trans (allL B X)

theorem rationalAbove {h l r x : Value} (B : Bracket h l r) (X : lt (atom 1) x) :
    less (point B) (rat x) ↔ AboveHeight h x := CutHost.right.trans (allU B X)

theorem unique {h l r : Value} (B : Bracket h l r) (Y : Point)
    (L0 : ∀ x, lt (atom 1) x → (less (rat x) Y ↔ BelowHeight h x))
    (U0 : ∀ x, lt (atom 1) x → (less Y (rat x) ↔ AboveHeight h x)) : CutHost.Same (point B) Y := by
  let X := point B
  have XL : X.L l := aMem B
  have YL : Y.L l := CutHost.left.mp ((L0 l B.start).mpr B.below)
  have above1 {Z : Point} {p : Value} (L : Z.L l) (U : Z.U p) : lt (atom 1) p :=
    TubePatch.smaller B.start (weak (CutAudit.separated Z.core L U))
  apply CutHost.tight
  · rintro ⟨p,P,Q⟩
    have H := above1 XL P
    exact disjoint H ((L0 p H).mp (CutHost.left.mpr Q)) ((allU B H).mp P)
  · rintro ⟨p,P,Q⟩
    have H := above1 YL P
    exact disjoint H ((allL B H).mp Q) ((U0 p H).mp (CutHost.right.mpr P))

theorem independent {h l r u v : Value} (B : Bracket h l r) (C : Bracket h u v) :
    CutHost.Same (point B) (point C) :=
  unique B (point C) (fun _ X => rationalBelow C X) (fun _ X => rationalAbove C X)

#print axioms point
#print axioms heightAlias
#print axioms rationalBelow
#print axioms rationalAbove
#print axioms independent
end CoefficientPole.LogInverseBracket0350
