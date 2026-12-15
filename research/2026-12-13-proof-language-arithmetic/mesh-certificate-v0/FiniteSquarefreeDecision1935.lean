import SupportExpose1935
import MasonGridRoot1935
import MarginScaleTransfer1935
import SingleGridDecision1930
set_option autoImplicit false
namespace CoefficientPole.FiniteSquarefreeDecision
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open AdjacentSplice (Same)
open RationalProgram (Form eval need verify Tree)
open MovingWindow (atom)
open StepMesh (Grid)
open MasonRawMultiplicityBasis (Basis)
open MasonGeneralRationalABC (Row)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read E)
open MasonGuardPacket (coefficients)
open FixedScaleGuardScan (test)
open SingleGridDecision (relax)
open SignedOrderCore

def form {p : Row} (B : Basis p.num) : Form :=
  QuotientPacket.expression ((support B).num.map atom)

private theorem recode {p : Row} (B : Basis p.num) (x : Value) :
    Same (eval (form B) x) (read (support B) x) := by
  unfold form
  rw [QuotientPacket.expression_eval]
  change Same (E x (support B).num) (read (support B) x)
  have h : (support B).den = 1 := rfl
  simp [MasonGuardRational.read,Same,RealLinear.mul,h]

def Answer (p : Row) (a b : Value) : Prop :=
  (∃ (n : Int) (s : Tree), verify a b s (.recip n (QuotientPacket.expression (coefficients p)))=true) ∨
  (∃ x, InWindow x a b ∧ (read p x).v=0) ∨
  MasonGridRoot.BoundedRoot a b (read p)

/-- For nonzero endpoints, one finite mesh at the derived scale suffices.
    This decision is relative to an already checked multiplicity basis. -/
theorem nonzero_window {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b)
    (A : (eval (form B) a).v ≠ 0) (D : (eval (form B) b).v ≠ 0) : Answer p a b := by
  let f := form B
  have F : RationalProgram.Safe a b f := QuotientPacket.safe ((support B).num.map atom)
  obtain ⟨K,X,Y⟩ := MarginScaleTransfer.endpoint_pair (eval f a) (eval f b) A D
  obtain ⟨n,pn,H⟩ := SupportExpose.exposes B K X Y
  let m := need a b f (2*n)
  let j := need a b f n
  have pm : 0<m := (RationalProgram.modulus F (mulPos (positive 1) pn)).1
  have pj : 0<j := (RationalProgram.modulus F pn).1
  obtain ⟨g⟩ := StepMesh.supply ab (max m j)
  let G := relax pm (Int.le_max_left m j) g
  let S := relax pj (Int.le_max_right m j) g
  cases ok : test f n G
  · obtain ⟨t,_,I,N⟩ := FixedScaleGuardScan.reject G ok
    have leaf := H t I N S
    rcases MasonGridRoot.leafOutcome F S leaf with ⟨x,W,Z⟩|⟨R,C,W,Z⟩
    · have z := (MasonSupportZero.zeroRecode (recode B x)).mp Z
      exact .inr (.inl ⟨x,W,(MasonSupportZero.exactZero B x).mp z⟩)
    · have Q := MasonRepresentedZero.sameRepresentedRoot B ⟨0,W⟩ C
        (MasonGridRoot.recodeZero (recode B) Z)
      exact .inr (.inr ⟨R,Q.1,W,Q.2⟩)
  have Gd := FixedScaleGuardScan.accept F pn G ok
  exact .inl (MasonGuardBox.checkedFromSupport B B.rows.length (Nat.le_refl _) ab
    (mulPos (positive 1) pn) (fun x I=>SquarefreeGuardTransfer.same_away
       (mulPos (positive 1) pn) (recode B x) (Gd x I)))

theorem window {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b) :
    Answer p a b := by
  have endpoint (x : Value) (H : (eval (form B) x).v=0) : (read p x).v=0 :=
    (MasonSupportZero.exactZero B x).mp ((MasonSupportZero.zeroRecode (recode B x)).mp H)
  by_cases A : (eval (form B) a).v=0
  · exact .inr (.inl ⟨a,⟨refl _,ab⟩,endpoint a A⟩)
  by_cases D : (eval (form B) b).v=0
  · exact .inr (.inl ⟨b,⟨ab,refl _⟩,endpoint b D⟩)
  exact nonzero_window B ab A D

#print axioms nonzero_window
#print axioms window
end CoefficientPole.FiniteSquarefreeDecision
