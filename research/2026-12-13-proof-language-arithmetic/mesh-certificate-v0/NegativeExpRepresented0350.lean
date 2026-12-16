import LogLeftBracketValue0350
import SignedRationalExp0350
set_option autoImplicit false
namespace CoefficientPole.NegativeExpRepresented0350
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (Point rat)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open RelationalTail (Lower Upper)
open RationalProgram (inv)
open OrientedCut (neg)
open NamedGraph (Agree constant)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph)
open SignedOrderCore (weak refl)

private theorem negPos {h : Value} (H : h.v<0) : 0<(neg h).v := Int.neg_pos_of_neg H
private theorem posLeft (h : Value) (H : h.v<0) : 0<(DeductiveExp0350.left (neg h)).v :=
  ReciprocalOrder0330.pointPositive (a:=atom 1) (by decide) (weak (DeductiveExp0350.bracket (neg h) (negPos H)).start)
private theorem posRight (h : Value) (H : h.v<0) : 0<(DeductiveExp0350.right (neg h)).v :=
  ReciprocalOrder0330.pointPositive (a:=atom 1) (by decide) (weak (DeductiveExp0350.rightPositive (neg h) (negPos H)))

abbrev left (h : Value) := inv (DeductiveExp0350.right (neg h))
abbrev rim (h : Value) := inv (DeductiveExp0350.left (neg h))

theorem bounds (h : Value) (H : h.v<0) :
    (SignedRationalExp0350.negative h H).L (left h) ∧
    (SignedRationalExp0350.negative h H).U (rim h) ∧ lt (rim h) (atom 1) := by
  let k := neg h
  have K := negPos H
  have TL := (DeductiveExp0350.tests k K).left
  have TR := (DeductiveExp0350.tests k K).right
  let p := DeductiveExp0350.left k
  have P := posLeft h H
  have Q := posRight h H
  have OP := (DeductiveExp0350.bracket k K).start
  have E := ReciprocalCutPoint0350.strict (by decide : 0<(atom 1).v) P OP
  refine ⟨.inr ⟨ReciprocalOrder0330.invPositive Q,?_⟩,
    ⟨ReciprocalOrder0330.invPositive P,?_⟩,E⟩
  · rw [ReciprocalOrder0330.involution Q]
    exact TR
  · rw [ReciprocalOrder0330.involution P]
    exact TL

theorem leftPositive (h : Value) (H : h.v<0) : 0<(left h).v :=
  ReciprocalOrder0330.invPositive (posRight h H)

theorem leftLt (h : Value) (H : h.v<0) : lt (left h) (atom 1) := by
  obtain ⟨L,U,R⟩ := bounds h H
  exact TubePatch.smaller (CutAudit.separated (SignedRationalExp0350.negative h H).core L U) (weak R)

def origin (h : Value) (H : h.v<0) : Inside (left h) (atom 1) (rat (atom 1)) :=
  ChartFreeDirectedFTC.inside_rat (weak (leftLt h H)) (refl _)

def endpoint (h : Value) (H : h.v<0) : Inside (left h) (atom 1) (SignedRationalExp0350.negative h H) :=
  ⟨fun _ P => CutAudit.down (SignedRationalExp0350.negative h H).core (weak P) (bounds h H).1,
    fun _ Q => CutAudit.up (SignedRationalExp0350.negative h H).core (weak (TubePatch.smaller (bounds h H).2.2 (weak Q))) (bounds h H).2.1⟩

theorem brackets (h : Value) (H : h.v<0) :
    LogLeftBracketValue0350.HeightBrackets (left h) h (SignedRationalExp0350.negative h H) := by
  let X := SignedRationalExp0350.negative h H
  obtain ⟨L,U,R⟩ := bounds h H
  intro k K
  obtain ⟨x,y,HX,HY,N⟩ := CutMesh.narrow X.core L U K
  have PL : ∃ p, le (left h) p ∧ X.L p ∧ le x p := by
    by_cases T : le (left h) x
    · exact ⟨x,T,HX,refl _⟩
    · exact ⟨left h,refl _,L,weak (Int.lt_of_not_ge T)⟩
  have QU : ∃ q, X.U q ∧ le q (rim h) ∧ le q y := by
    by_cases T : le y (rim h)
    · exact ⟨y,HY,T,refl _⟩
    · exact ⟨rim h,U,refl _,weak (Int.lt_of_not_ge T)⟩
  obtain ⟨p,P,PX,XP⟩ := PL
  obtain ⟨q,QX,Q,QY⟩ := QU
  have PQ := CutAudit.separated X.core PX QX
  have PP := ReciprocalOrder0330.pointPositive (leftPositive h H) P
  have QQ := ReciprocalOrder0330.pointPositive PP (weak PQ)
  refine ⟨p,q,P,TubePatch.larger Q R,PX,QX,⟨?_,?_⟩,
    (SignedRationalExp0350.negativeTests h H PP).1.mp PX,
    (SignedRationalExp0350.negativeTests h H QQ).2.mp QX⟩
  · exact fun T => N (CutMesh.left K XP (CutMesh.right K QY T))
  · exact fun T => Int.not_le_of_gt (RelationalTail.pos K T) (weak PQ)

theorem value (h : Value) (H : h.v<0) :
    Agree (intrinsic graph (origin h H) (endpoint h H)) (constant h) :=
  LogLeftBracketValue0350.agrees (leftPositive h H) (leftLt h H) (refl _) (origin h H) (endpoint h H) (brackets h H)

#print axioms bounds
#print axioms brackets
#print axioms value
end CoefficientPole.NegativeExpRepresented0350
