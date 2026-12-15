import MasonOuterWeightedActual1620
set_option autoImplicit false
namespace CoefficientPole.MasonBilateralActual
open MasonExternalSparse (Packet external_agrees)
open MasonWeightedActual (goods terminal_shape source)
open MasonOuterWeightedActual (rawTags Positive positive)
open MasonOuterWeights (fromEntries from_entries)
open StockSparseBasis (Entry taggedProduct)
open MasonWeightedPacket (tagResult)
open IntegerRowArithmetic (product scale_coeff)
open MasonStripScale (Rel)

def tags {p q : List Int} {es fs : List Entry} (P : Packet p es) (Q : Packet q fs) : List Entry :=
  rawTags es fs (goods P) (goods Q) P.pairwiseRows Q.pairwiseRows

def inputRel {p : List Int} {es : List Entry} (P : Packet p es) : Rel p (taggedProduct es) :=
  ⟨P.l,P.r,P.leftLive,P.rightLive,fun k=>(scale_coeff _ _ _).symm.trans
    ((P.identity k).trans (scale_coeff _ _ _))⟩

/-- The source of the output is the literal raw product, with both
    independently supplied scalar stocks accounted for. -/
def packet {p q : List Int} {es fs : List Entry} (P : Packet p es) (Q : Packet q fs) :
    Packet (product p q) (tagResult (tags P Q)) :=
  source (MasonBasisRestock.productRel (inputRel P) (inputRel Q))
    (MasonOuterWeightedActual.packet es fs (goods P) (goods Q) P.pairwiseRows Q.pairwiseRows)

theorem actual {p q : List Int} {es fs : List Entry} (P : Packet p es) (Q : Packet q fs)
    (A : Positive es) (B : Positive fs) :
    ∃ out : MasonCompactReport.Output (product p q),
      MasonCompactReport.compute (product p q)=some out ∧ out.entries=tagResult (tags P Q) :=
  external_agrees (terminal_shape _
    (positive (MasonOuterOverlap.compile (goods P) (goods Q) P.pairwiseRows Q.pairwiseRows).trace
      (fromEntries es) (fromEntries fs) ((from_entries es).symm ▸ A) ((from_entries fs).symm ▸ B)))
    (packet P Q)

#print axioms inputRel
#print axioms packet
#print axioms actual
end CoefficientPole.MasonBilateralActual
