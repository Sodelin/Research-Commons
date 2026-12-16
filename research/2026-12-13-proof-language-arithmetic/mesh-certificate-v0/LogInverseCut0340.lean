import LogHeightBracket0335
set_option autoImplicit false
namespace CoefficientPole.LogInverseCut0340
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt Core)
open WindowSlope (le)
open WindowOscillation (InWindow)
open RelationalTail (Lower Upper Supply Sep)
open LogPositivity0335 (interval)
open LogHeightBracket0335 (leftEndpoint unitBracket)
open SignedOrderCore (weak refl)

abbrev a : Value := leftEndpoint
abbrev b : Value := atom 8

def below (x : Value) : Prop := Upper (interval (atom 1) x) (atom 1)
def above (x : Value) : Prop := Lower (interval (atom 1) x) (atom 1)

def L (x : Value) : Prop := lt x a ∨ InWindow x a b ∧ below x
def U (x : Value) : Prop := lt b x ∨ InWindow x a b ∧ above x

theorem aWindow : InWindow a a b := ⟨refl _,by change (3:Int)*1≤8*2; decide⟩
theorem bWindow : InWindow b a b := ⟨aWindow.2,refl _⟩

theorem aMem : L a := .inr ⟨aWindow,unitBracket.1⟩
theorem bMem : U b := .inr ⟨bWindow,unitBracket.2⟩

private theorem lt_le {x y z : Value} (p : lt x y) (q : le y z) : lt x z := by
  open SignedOrderCore PairArithmetic in
  have f := ltScale z.pos p
  open SignedOrderCore PairArithmetic in
  have g := scale x.pos q
  open SignedOrderCore PairArithmetic in
  apply ltUnscale y.pos
  open SignedOrderCore PairArithmetic in
  simp only [slide,timesComm,switch] at f g ⊢
  exact Int.lt_of_lt_of_le f g

private theorem le_lt {x y z : Value} (p : le x y) (q : lt y z) : lt x z := by
  open SignedOrderCore PairArithmetic in
  have f := scale z.pos p
  open SignedOrderCore PairArithmetic in
  have g := ltScale x.pos q
  open SignedOrderCore PairArithmetic in
  apply ltUnscale y.pos
  open SignedOrderCore PairArithmetic in
  simp only [slide,timesComm,switch] at f g ⊢
  exact Int.lt_of_le_of_lt f g

theorem inputAboveOne {x : Value} (X : InWindow x a b) : lt (atom 1) x :=
  lt_le (by decide : lt (atom 1) a) X.1

theorem disjoint {x : Value} (X : InWindow x a b) (L0 : below x) (U0 : above x) : False := by
  have P := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) (inputAboveOne X)
  have C := MetricChart.core P.1 P.2
  exact C.apart (atom 1) U0 L0

theorem apart (x : Value) (L0 : L x) (U0 : U x) : False := by
  rcases L0 with LX|⟨X,LX⟩
  · rcases U0 with UX|⟨X,UX⟩
    · have Q : lt x b := lt_le LX aWindow.2
      exact Int.not_le_of_gt UX (weak Q)
    · exact Int.not_le_of_gt LX X.1
  · rcases U0 with UX|⟨_,UX⟩
    · exact Int.not_le_of_gt UX X.2
    · exact disjoint X LX UX

def InteriorLocated : Prop :=
  ∀ x y, InWindow x a b → InWindow y a b → lt x y → below x ∨ above y

def InteriorRound : Prop :=
  (∀ x, InWindow x a b → below x → ∃ y, lt x y ∧ InWindow y a b ∧ below y) ∧
  (∀ x, InWindow x a b → above x → ∃ y, lt y x ∧ InWindow y a b ∧ above y)

/-- The elementary extension cases are kept separate from logarithmic
    locatedness. No test of whether a completed logarithm equals one. -/
theorem located (H : InteriorLocated) (x y : Value) (XY : lt x y) : L x ∨ U y := by
  by_cases XA : lt x a
  · exact .inl (.inl XA)
  by_cases BY : lt b y
  · exact .inr (.inl BY)
  have A : le a x := Int.le_of_not_gt XA
  have B : le y b := Int.le_of_not_gt BY
  have X : InWindow x a b := ⟨A,Spike.Stack.transV (weak XY) B⟩
  have Y : InWindow y a b := ⟨Spike.Stack.transV A (weak XY),B⟩
  exact (H x y X Y XY).imp (fun P => .inr ⟨X,P⟩) (fun P => .inr ⟨Y,P⟩)

theorem roundL (R : InteriorRound) (x : Value) (X : L x) : ∃ y, lt x y ∧ L y := by
  rcases X with X|⟨W,F⟩
  · exact ⟨a,X,aMem⟩
  obtain ⟨y,Y,W,F⟩ := R.1 x W F
  exact ⟨y,Y,.inr ⟨W,F⟩⟩

theorem roundU (R : InteriorRound) (x : Value) (X : U x) : ∃ y, lt y x ∧ U y := by
  rcases X with X|⟨W,F⟩
  · exact ⟨b,X,bMem⟩
  obtain ⟨y,Y,W,F⟩ := R.2 x W F
  exact ⟨y,Y,.inr ⟨W,F⟩⟩

/-- A concrete Dedekind point once locatedness and roundedness of the inverse
    predicates are supplied. Its definitions involve only rational integrals. -/
def inverse (H : InteriorLocated) (R : InteriorRound) : CutHost.Point :=
  ⟨L,U,⟨apart,located H,roundL R,roundU R⟩,⟨a,aMem⟩,⟨b,bMem⟩⟩

theorem bracket (H : InteriorLocated) (R : InteriorRound) :
    CutHost.less (CutHost.rat a) (inverse H R) ∧ CutHost.less (inverse H R) (CutHost.rat b) :=
  ⟨CutHost.left.mpr aMem,CutHost.right.mpr bMem⟩

#print axioms inverse
#print axioms bracket
end CoefficientPole.LogInverseCut0340
