import RawEndpointFast2205
import MasonBasisCoverage1940
set_option autoImplicit false
namespace CoefficientPole.SupportEndpointFast2210
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonGuardRational (read)
open MasonSquarefreeSupport (support)
open PolynomialDecisionNamed2200 (NamedRoot)
open RawEndpointFast2205 (Hit)
open WindowSlope (le)

theorem opposite {p : Row} (B : Basis p.num) (a b : Value) (O : le a b)
    (H : ((read (support B) a).v≤0 ∧ 0≤(read (support B) b).v) ∨
      (0≤(read (support B) a).v ∧ (read (support B) b).v≤0)) : NamedRoot p a b := by
  let f := MasonGridRoot.supportForm (p:=p) B
  have S : RationalProgram.Safe a b f := MasonGridRoot.supportSafe B a b
  have L := RawEndpointFast2205.sides (MasonGridRoot.supportRecode (p:=p) B a)
  have R := RawEndpointFast2205.sides (MasonGridRoot.supportRecode (p:=p) B b)
  have W : MasonGridRoot.BoundedRoot a b (RationalProgram.eval f) := by
    rcases H with H|H
    · exact MasonGridRoot.increasing S O (L.1.mpr H.1) (R.2.mpr H.2)
    · exact MasonGridRoot.decreasing S O (L.2.mpr H.1) (R.1.mpr H.2)
  obtain ⟨F,C,I,Z⟩ := W
  have T := MasonGridRoot.recodeZero (MasonGridRoot.supportRecode (p:=p) B) Z
  exact BernsteinBracketNamed2200.constructive p O
    ⟨F,C,I,(MasonRepresentedZero.sameCut B ⟨0,I⟩).mp T⟩

def probeBasis {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) :
    Option { _h : Hit // NamedRoot p a b } :=
  if L : (read (support B) a).v=0 then
    some ⟨.left,PolynomialDecisionNamed2200.exactZeroBridge p a b a O ⟨Int.le_refl _,O⟩
      ((MasonSupportZero.exactZero B a).mp L)⟩
  else if R : (read (support B) b).v=0 then
    some ⟨.right,PolynomialDecisionNamed2200.exactZeroBridge p a b b O ⟨O,Int.le_refl _⟩
      ((MasonSupportZero.exactZero B b).mp R)⟩
  else if H : ((read (support B) a).v≤0 ∧ 0≤(read (support B) b).v) ∨
      (0≤(read (support B) a).v ∧ (read (support B) b).v≤0) then
    some ⟨.change,opposite B a b O H⟩
  else none

def probe (p : Row) (a b : Value) (O : le a b) : Option { h : Hit // NamedRoot p a b } :=
  match MasonBasisCoverage.classify p.num with
  | .identicallyZero _ E =>
    some ⟨.left,PolynomialDecisionNamed2200.exactZeroBridge p a b a O
      ⟨Int.le_refl _,O⟩ (MasonBasisCoverage.allZeroReads p E a)⟩
  | .nonzero _ _ B _ => probeBasis B a b O

def label (p : Row) (a b : Value) (O : le a b) : Option Hit :=
  (probe p a b O).map Subtype.val

theorem sameReadout {p : Row} (B : Basis p.num) (a b : Value) (O : le a b) :
    (probeBasis (p:=p) B a b O).map Subtype.val = RawEndpointFast2205.label (support B) a b O := by
  unfold probeBasis RawEndpointFast2205.label RawEndpointFast2205.probe
  by_cases L : (read (support B) a).v=0
  · rw [dif_pos L,dif_pos L] <;> rfl
  rw [dif_neg L,dif_neg L]
  by_cases R : (read (support B) b).v=0
  · rw [dif_pos R,dif_pos R] <;> rfl
  rw [dif_neg R,dif_neg R]
  by_cases H : ((read (support B) a).v≤0 ∧ 0≤(read (support B) b).v) ∨
      (0≤(read (support B) a).v ∧ (read (support B) b).v≤0)
  · rw [dif_pos H,dif_pos H] <;> rfl
  · rw [dif_neg H,dif_neg H] <;> rfl

open MovingWindow (atom)
def repeated : Row := ⟨[1,-4,4],1,by decide⟩

theorem repeated_hit : label repeated (atom 0) (atom 1) (by decide) = some .change :=
  by decide

theorem raw_miss : RawEndpointFast2205.label repeated (atom 0) (atom 1) (by decide) = none :=
  by decide

#print axioms sameReadout
#print axioms opposite
#print axioms probeBasis
#print axioms probe
#print axioms repeated_hit
#print axioms raw_miss
end CoefficientPole.SupportEndpointFast2210
