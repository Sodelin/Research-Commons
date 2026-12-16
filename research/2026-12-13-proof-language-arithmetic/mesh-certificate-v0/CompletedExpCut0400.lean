import CompletedHeightLogBracket0400
import NegativeExpRepresented0350
import CompletedSignedQuotientForward0255
import RepresentedLogBracket0340
set_option autoImplicit false
namespace CoefficientPole.CompletedExpCut0400
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt)
open WindowSlope (le)
open CutHost (Point less rat)
open ClosureTag (Inside)
open RelationalTail (Lower Upper)
open LogReciprocity0350 (log)
open CompletedHeightLogBracket0400 (logPoint)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph)
open SignedOrderCore (weak refl)
local notation "expQ" => SignedRationalExp0350.exp

private theorem rationalOrder (h : Value) : less (rat (atom 0)) (expQ h) := by
  unfold SignedRationalExp0350.exp
  split
  · rename_i P
    apply CutHost.trans (Y:=rat (atom 1))
    · exact CutHost.embed.mpr (by decide)
    · exact DeductiveExp0350.positive h P
  split
  · rename_i N
    have B : (SignedRationalExp0350.negative h N).L (NegativeExpRepresented0350.left h) :=
      (NegativeExpRepresented0350.bounds h N).1
    have A := (NegativeExpRepresented0350.bounds h N).2.1.1
    have Z : 0<(NegativeExpRepresented0350.left h).v :=
      ReciprocalOrder0330.invPositive (ReciprocalOrder0330.pointPositive
        (a:=atom 1) (by decide) (weak (DeductiveExp0350.rightPositive (OrientedCut.neg h) (Int.neg_pos_of_neg N))))
    have K : le (atom 0) (NegativeExpRepresented0350.left h) := by
      change 0* (NegativeExpRepresented0350.left h).d ≤ (NegativeExpRepresented0350.left h).v*1
      simpa only [Int.zero_mul,Int.mul_one] using Int.le_of_lt Z
    exact CutHost.left.mpr (CutAudit.down (SignedRationalExp0350.negative h N).core K B)
  · exact CutHost.embed.mpr (by decide)

private theorem posFromUpper {h p : Value} (P : (expQ h).U p) : 0<p.v := by
  have T := CutAudit.separated (expQ h).core (CutHost.left.mp (rationalOrder h)) P
  change 0*p.d < p.v*1 at T
  simpa only [Int.zero_mul,Int.mul_one] using T

private theorem nonposFromLower (h : Value) {p : Value} (P : p.v≤0) : (expQ h).L p := by
  have T : le p (atom 0) := by
    change p.v*1 ≤ 0*p.d
    have T := Int.mul_le_mul_of_nonneg_right P (by decide : (0:Int)≤1)
    rw [Int.zero_mul] at T ⊢
    exact T
  exact CutAudit.down (expQ h).core T (CutHost.left.mp (rationalOrder h))

theorem logStrict {x y : Value} (X : 0<x.v) (Y : 0<y.v) (XY : lt x y) :
    less (logPoint x X) (logPoint y Y) :=
  CompletedHeightLogBracket0400.strict X Y XY

def L (T : Point) (p : Value) := ∃ h, T.L h ∧ (expQ h).L p
def U (T : Point) (p : Value) := ∃ h, T.U h ∧ (expQ h).U p

theorem lowerTest {T : Point} {p : Value} (P : 0<p.v) :
    L T p ↔ less (logPoint p P) T := by
  constructor
  · rintro ⟨h,H,V⟩
    exact ⟨h,(SignedRationalExp0350.exactTests h p P).1.mp V,H⟩
  · rintro ⟨h,V,H⟩
    exact ⟨h,H,(SignedRationalExp0350.exactTests h p P).1.mpr V⟩

theorem upperTest {T : Point} {p : Value} (P : 0<p.v) :
    U T p ↔ less T (logPoint p P) := by
  constructor
  · rintro ⟨h,H,V⟩
    exact ⟨h,H,(SignedRationalExp0350.exactTests h p P).2.mp V⟩
  · rintro ⟨h,H,V⟩
    exact ⟨h,H,(SignedRationalExp0350.exactTests h p P).2.mpr V⟩

theorem core (T : Point) : CutAudit.Core (L T) (U T) := by
  constructor
  · intro p A B
    obtain ⟨h,H,V⟩ := B
    have P := posFromUpper V
    exact CutHost.asymm ((lowerTest P).mp A) ((upperTest P).mp ⟨h,H,V⟩)
  · intro p q PQ
    by_cases P : 0<p.v
    · have Q := ReciprocalOrder0330.pointPositive P (weak PQ)
      exact (CutHost.cotrans (logStrict P Q PQ) T).imp ((lowerTest P).mpr) ((upperTest Q).mpr)
    · obtain ⟨h,H⟩ := T.left
      exact .inl ⟨h,H,nonposFromLower h (Int.le_of_not_gt P)⟩
  · rintro p ⟨h,H,P⟩
    obtain ⟨q,EQ,Q⟩ := (expQ h).core.left p P
    exact ⟨q,EQ,h,H,Q⟩
  · rintro p ⟨h,H,P⟩
    obtain ⟨q,EQ,Q⟩ := (expQ h).core.right p P
    exact ⟨q,EQ,h,H,Q⟩

/-- Completed-height inverse, with no rational bound selected to define it.
    Rational witnesses occur only in the propositions defining its cuts. -/
def exp (T : Point) : Point := by
  refine ⟨L T,U T,core T,?_,?_⟩
  · obtain ⟨h,H⟩ := T.left
    obtain ⟨p,P⟩ := (expQ h).left
    exact ⟨p,h,H,P⟩
  · obtain ⟨h,H⟩ := T.right
    obtain ⟨p,P⟩ := (expQ h).right
    exact ⟨p,h,H,P⟩

theorem positive (T : Point) : less (rat (atom 0)) (exp T) := by
  obtain ⟨h,H⟩ := T.left
  exact CutHost.left.mpr ⟨h,H,CutHost.left.mp (rationalOrder h)⟩

theorem chart (T : Point) :
    ∃ a b : Value, 0<a.v ∧
      lt a (atom 1) ∧ lt (atom 1) b ∧ (exp T).L a ∧ (exp T).U b := by
  obtain ⟨a,b,A,B,A1,B1,L,U⟩ := CompletedHeightLogBracket0400.surrounds T
  exact ⟨a,b,A,A1,B1,(lowerTest A).mpr L,(upperTest B).mpr U⟩

#print axioms logStrict
#print axioms lowerTest
#print axioms upperTest
#print axioms exp
#print axioms chart
end CoefficientPole.CompletedExpCut0400
