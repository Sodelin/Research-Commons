import MasonBracketRoot1930
import GridRootOutcome1925
set_option autoImplicit false
namespace CoefficientPole.MasonGridRoot
open ModulusZone (Value)
open MovingWindow (Near atom)
open RelationalTail (Family Late)
open NamedGraph (Agree image constant)
open WindowSlope (le)
open WindowOscillation (InWindow)
open AdjacentSplice (Same)
open RationalProgram (Form eval Safe)
open BracketRootInterface (Name late_bounds)
open SignedOrderCore PairArithmetic
open GaugeReplay (carrySep)
open StepMesh (Grid ordered)
open OrientedCut (neg)
open MasonRepresentedZero (IsZero sameRepresentedRoot)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read)

def BoundedRoot (a b : Value) (f : Value → Value) : Prop :=
  ∃ F : Family, CutShape.IsCut F ∧
    (∀ x, Late F 0 x → InWindow x a b) ∧ IsZero f F

theorem recodeZero {f g : Value→Value} (E : ∀ x, Same (f x) (g x)) {F : Family}
    (H : IsZero f F) : IsZero g F := by
  constructor
  · intro n N
    obtain ⟨i,I⟩ := H.1 n N
    refine ⟨i,?_⟩
    rintro _ _ ⟨j,J,x,X,rfl⟩ ⟨l,L,rfl⟩ V
    exact I _ _ ⟨j,J,x,X,rfl⟩ ⟨l,L,rfl⟩ (carrySep rfl (E x).symm V)
  · intro n N
    obtain ⟨i,I⟩ := H.2 n N
    refine ⟨i,?_⟩
    rintro _ _ ⟨l,L,rfl⟩ ⟨j,J,x,X,rfl⟩ V
    exact I _ _ ⟨l,L,rfl⟩ ⟨j,J,x,X,rfl⟩ (carrySep (E x).symm rfl V)

private theorem unneg {f : Value→Value} {F : Family} (H : IsZero (fun x=>neg (f x)) F) :
    IsZero f F := by
  constructor
  · intro k K
    obtain ⟨n,N⟩ := H.2 k K
    refine ⟨n,?_⟩
    rintro _ _ ⟨j,J,x,X,rfl⟩ ⟨i,I,rfl⟩ bad
    exact N _ _ ⟨i,I,rfl⟩ ⟨j,J,x,X,rfl⟩ (OrientedCut.reflected.mpr bad)
  · intro k K
    obtain ⟨n,N⟩ := H.1 k K
    refine ⟨n,?_⟩
    rintro _ _ ⟨i,I,rfl⟩ ⟨j,J,x,X,rfl⟩ bad
    exact N _ _ ⟨j,J,x,X,rfl⟩ ⟨i,I,rfl⟩ (OrientedCut.reflected.mpr bad)

theorem increasing {f : Form} {a b : Value} (F : Safe a b f) (o : le a b)
    (A : (eval f a).v≤0) (B : 0≤(eval f b).v) : BoundedRoot a b (eval f) := by
  let P := SignedBisection.packet (eval f) o A B
  have R := SignedBisection.program o A B F
  exact ⟨Name P,R.1,fun _ X=>late_bounds X,R.2⟩

theorem decreasing {f : Form} {a b : Value} (F : Safe a b f) (o : le a b)
    (A : 0≤(eval f a).v) (B : (eval f b).v≤0) : BoundedRoot a b (eval f) := by
  have L : (neg (eval f a)).v≤0 := by simpa only [Int.neg_zero] using negOrder A
  have R : 0≤(neg (eval f b)).v := by simpa only [Int.neg_zero] using negOrder B
  let P := SignedBisection.packet (fun x=>neg (eval f x)) o L R
  have H := LocalBracketRoot.root_on P (by
    intro k K
    obtain ⟨M,W⟩ := RationalProgram.modulus F K
    refine ⟨_,M,?_⟩
    intro x y X Y N
    have R := W x y X Y N
    exact ⟨fun h=>R.2 (OrientedCut.reflected.mp h),fun h=>R.1 (OrientedCut.reflected.mp h)⟩)
  exact ⟨Name P,H.1,fun _ X=>late_bounds X,unneg H.2⟩

private theorem restrict {f : Form} {a b x y : Value} (H : Safe a b f)
    (A : le a x) (B : le y b) : Safe x y f := by
  induction f with
  | input => exact True.intro
  | const => exact True.intro
  | sum f g i j => exact ⟨i H.1,j H.2⟩
  | prod f g i j => exact ⟨i H.1,j H.2⟩
  | recip n f i =>
    exact ⟨i H.1,H.2.1,fun t T=>H.2.2 t ⟨Spike.Stack.transV A T.1,Spike.Stack.transV T.2 B⟩⟩

theorem leafOutcome {f : Form} {a b : Value} {m : Int}
    (F : Safe a b f) (g : Grid m a b) (J : GeneratedGridSigns.leafEvent f g) :
    (∃ x, InWindow x a b ∧ (eval f x).v=0) ∨ BoundedRoot a b (eval f) := by
  induction g with
  | @leaf a b o W =>
    rcases J with A|B|⟨A,B⟩|⟨A,B⟩
    · exact .inl ⟨a,⟨refl _,o⟩,A⟩
    · exact .inl ⟨b,⟨o,refl _⟩,B⟩
    · exact .inr (increasing F o (weak A) (weak B))
    · exact .inr (decreasing F o (weak A) (weak B))
  | @join a b c L R il ir =>
    rcases J with H|H
    · rcases il (restrict F (refl _) (ordered R)) H with A|A
      · obtain ⟨x,X,Z⟩ := A
        exact .inl ⟨x,⟨X.1,Spike.Stack.transV X.2 (ordered R)⟩,Z⟩
      · obtain ⟨F,C,W,Z⟩ := A
        exact .inr ⟨F,C,fun x X=>⟨(W x X).1,Spike.Stack.transV (W x X).2 (ordered R)⟩,Z⟩
    · rcases ir (restrict F (ordered L) (refl _)) H with A|A
      · obtain ⟨x,X,Z⟩ := A
        exact .inl ⟨x,⟨Spike.Stack.transV (ordered L) X.1,X.2⟩,Z⟩
      · obtain ⟨F,C,W,Z⟩ := A
        exact .inr ⟨F,C,fun x X=>⟨Spike.Stack.transV (ordered L) (W x X).1,(W x X).2⟩,Z⟩

def supportForm {p : Row} (B : Basis p.num) : Form :=
  QuotientPacket.expression (MasonGuardPacket.coefficients (support B))

theorem supportSafe {p : Row} (B : Basis p.num) (a b : Value) : Safe a b (supportForm B) := by
  unfold supportForm
  induction MasonGuardPacket.coefficients (support B) with
  | nil => exact True.intro
  | cons c cs ih => exact ⟨⟨True.intro,ih⟩,True.intro⟩

theorem supportRecode {p : Row} (B : Basis p.num) (x : Value) :
    Same (eval (supportForm B) x) (read (support B) x) := by
  unfold supportForm
  rw [QuotientPacket.expression_eval]
  exact MasonGuardPacket.readPacket _ _

theorem actual {p : Row} (B : Basis p.num) {a b : Value} {m : Int} (g : Grid m a b)
    (J : GeneratedGridSigns.leafEvent (supportForm B) g) :
    (∃ x, InWindow x a b ∧ (read p x).v=0) ∨ BoundedRoot a b (read p) := by
  rcases leafOutcome (supportSafe B a b) g J with ⟨x,X,Z⟩|⟨F,C,W,Z⟩
  · exact .inl ⟨x,X,(MasonSupportZero.exactZero B x).mp ((MasonSupportZero.zeroRecode (supportRecode B x)).mp Z)⟩
  · exact .inr ⟨F,C,W,((sameRepresentedRoot B ⟨0,W⟩ C (recodeZero (supportRecode B) Z)).2)⟩

#print axioms leafOutcome
#print axioms actual
end CoefficientPole.MasonGridRoot
