import GuardScaleThreshold1915
import MasonGuardBox1915
set_option autoImplicit false
namespace CoefficientPole.SupportScanBridge1920
open ModulusZone (Value)
open WindowSlope (le)
open StepMesh (Grid)
open PoleFixture (In)
open RationalProgram (Away need verify Tree)
open AdjacentSplice (Same)
open FixedScaleGuardScan (test)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support lower)
open MasonGuardPacket (coefficients readPacket)
open MasonGuardRational (read literal)
open SquarefreeGuardTransfer (same_away factor_guard box_mag)
open SignedOrderCore

def supportForm {p : Row} (B : Basis p.num) : RationalProgram.Form :=
  QuotientPacket.expression (coefficients (support B))

/-- A successful support scan compiles an actual guard for the original
    denominator. Both factor identity and cofactor bound are derived. -/
theorem sound {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b) {n : Int}
    (pn : 0<n) (g : Grid (need a b (supportForm B) (2*n)) a b)
    (yes : test (supportForm B) n g = true) :
    ∃ (k : Int) (s : Tree), verify a b s (.recip k (QuotientPacket.expression (coefficients p)))=true := by
  have C := FixedScaleGuardScan.accept (QuotientPacket.safe (coefficients (support B))) pn g yes
  apply MasonGuardBox.checkedFromSupport B B.rows.length (Nat.le_refl _) ab (mulPos (positive 1) pn)
  intro x I
  have h := C x I
  change Away (2*n) (RationalProgram.eval (QuotientPacket.expression (coefficients (support B))) x) at h
  rw [QuotientPacket.expression_eval] at h
  exact same_away (mulPos (positive 1) pn) (readPacket (support B) x) h

/-- Conversely any actual guard for the original denominator yields a
    successful scale of the squarefree support scan. -/
theorem complete {p : Row} (B : Basis p.num) {a b : Value} (ab : le a b)
    {n : Int} {s : Tree} (h : verify a b s (.recip n (QuotientPacket.expression (coefficients p)))=true) :
    ∃ (k : Int) (_ : 0<k) (g : Grid (need a b (supportForm B) (2*k)) a b),
      test (supportForm B) k g = true := by
  obtain ⟨_,pn,H⟩ := RationalProgram.sound h
  obtain ⟨L,pL,M⟩ := MasonGuardBox.quotientBox (MasonSquarefreeSupport.lower B).quotient a b
  have P := mulPos pn pL
  obtain ⟨g⟩ := StepMesh.supply ab (need a b (supportForm B) (2*(n*L)))
  refine ⟨n*L,P,g,GuardScaleThreshold.eventual P ?_ (refl _) g⟩
  intro x I
  have hx := H x I
  rw [QuotientPacket.expression_eval] at hx
  have K := factor_guard pn pL (literal (MasonSquarefreeSupport.lower B) x) (same_away pn (readPacket p x) hx) (box_mag (M x I))
  change Away (n*L) (RationalProgram.eval (QuotientPacket.expression (coefficients (support B))) x)
  rw [QuotientPacket.expression_eval]
  exact same_away P (readPacket (support B) x).symm K

#print axioms sound
#print axioms complete
end CoefficientPole.SupportScanBridge1920
