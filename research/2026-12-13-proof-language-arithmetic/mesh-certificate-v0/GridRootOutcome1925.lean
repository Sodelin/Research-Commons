import RationalTaylorReserve1920
import SignedBisection1920
set_option autoImplicit false
namespace GridRootOutcome
open ModulusZone (Value)
open MovingWindow (atom Near)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Late)
open NamedGraph (Agree image constant)
open RationalProgram (Form Safe eval)
open StepMesh (Grid ordered)
open OrientedCut (neg)
open BracketRootInterface (Name)

def Root (f : Form) : Prop := ∃ F : Family, CutShape.IsCut F ∧
    Agree (image (fun x y=>y=eval f x) F) (constant (atom 0))

private theorem unneg {f : Form} {F : Family}
    (H : Agree (image (fun x y=>y=neg (eval f x)) F) (constant (atom 0))) :
    Agree (image (fun x y=>y=eval f x) F) (constant (atom 0)) := by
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

theorem descending {f : Form} {a b : Value} (F : Safe a b f) (o : le a b)
    (A : 0≤(eval f a).v) (B : (eval f b).v≤0) : Root f := by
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
  exact ⟨_,H.1,unneg H.2⟩

private theorem restrict {f : Form} {a b x y : Value} (H : Safe a b f)
    (A : le a x) (B : le y b) : Safe x y f := by
  induction f with
  | input => exact True.intro
  | const => exact True.intro
  | sum f g i j => exact ⟨i H.1,j H.2⟩
  | prod f g i j => exact ⟨i H.1,j H.2⟩
  | recip n f i =>
    exact ⟨i H.1,H.2.1,fun t T=>H.2.2 t ⟨Spike.Stack.transV A T.1,Spike.Stack.transV T.2 B⟩⟩

/-- An actual leaf event yields a rational witness or a constructed
    zero cut, with either orientation accepted. -/
theorem outcome {f : Form} {a b : Value} {m : Int}
    (F : Safe a b f) (g : Grid m a b) (J : GeneratedGridSigns.leafEvent f g) :
    (∃ x, PoleFixture.In a b x ∧ (eval f x).v=0) ∨ Root f := by
  induction g with
  | @leaf a b o W =>
    rcases J with A|B|⟨A,B⟩|⟨A,B⟩
    · exact .inl ⟨a,⟨refl _,o⟩,A⟩
    · exact .inl ⟨b,⟨o,refl _⟩,B⟩
    · have R := SignedBisection.program o (weak A) (weak B) F
      exact .inr ⟨_,R.1,R.2⟩
    · exact .inr (descending F o (weak A) (weak B))
  | @join a b c L R il ir =>
    rcases J with H|H
    · rcases il (restrict F (refl _) (ordered R)) H with A|A
      · obtain ⟨x,X,Z⟩ := A
        exact .inl ⟨x,⟨X.1,Spike.Stack.transV X.2 (ordered R)⟩,Z⟩
      exact .inr A
    rcases ir (restrict F (ordered L) (refl _)) H with A|A
    · obtain ⟨x,X,Z⟩ := A
      exact .inl ⟨x,⟨Spike.Stack.transV (ordered L) X.1,X.2⟩,Z⟩
    exact .inr A

#print axioms descending
#print axioms outcome
end GridRootOutcome
