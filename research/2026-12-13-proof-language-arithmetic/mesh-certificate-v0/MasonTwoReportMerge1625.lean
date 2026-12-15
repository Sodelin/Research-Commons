import MasonActualMergeFixtures1625
import MasonBilateralActual1625
import MasonSignedMultiplication1625
set_option autoImplicit false
namespace CoefficientPole.MasonActualMergeAdapter
open MasonCompactReport (Output compute)
open StockSparseBasis (Entry)
open IntegerRowArithmetic (product)
open MasonSignedContentReadout (signed)

def mergedEntries {p q : List Int} {A : Output p} {B : Output q}
    (h : compute p=some A) (k : compute q=some B) : List Entry :=
  MasonWeightedPacket.tagResult (MasonBilateralActual.tags (packet h) (packet k))

def mergedPacket {p q : List Int} {A : Output p} {B : Output q}
    (h : compute p=some A) (k : compute q=some B) :
    MasonExternalSparse.Packet (product p q) (mergedEntries h k) :=
  MasonBilateralActual.packet (packet h) (packet k)

/-- Two accepted computed reports suffice. No extra supplied factors,
    tag lengths, guards between the sources, or cross-stock guesses. -/
theorem actual_merge {p q : List Int} {A : Output p} {B : Output q}
    (h : compute p=some A) (k : compute q=some B) :
    ∃ out : Output (product p q), compute (product p q)=some out ∧
      out.entries=mergedEntries h k ∧ signed (product p q)=signed p*signed q := by
  obtain ⟨out,H,E⟩ := MasonBilateralActual.actual (packet h) (packet k) A.positiveExponents B.positiveExponents
  exact ⟨out,H,E,MasonSignedMultiplication.signed_mul p q⟩

theorem direct_merge_fixture :
    let A := MasonCompactDomain.verified (p:=[2,2,-2,-2]) ⟨3,by decide⟩
    let B := MasonCompactDomain.verified (p:=[-12,0,9,3]) ⟨3,by decide⟩
    mergedEntries A.2 B.2=[(2,[-2,-1,2,1])] := by
  let A := MasonCompactDomain.verified (p:=[2,2,-2,-2]) ⟨3,by decide⟩
  let B := MasonCompactDomain.verified (p:=[-12,0,9,3]) ⟨3,by decide⟩
  change mergedEntries A.2 B.2=_
  obtain ⟨O,H,E,_⟩ := actual_merge A.2 B.2
  have V := double_scaled_partial_overlap.2.2.1
  rw [H] at V
  exact E.symm.trans (Option.some.inj V)

#print axioms mergedPacket
#print axioms actual_merge
#print axioms direct_merge_fixture
end CoefficientPole.MasonActualMergeAdapter
