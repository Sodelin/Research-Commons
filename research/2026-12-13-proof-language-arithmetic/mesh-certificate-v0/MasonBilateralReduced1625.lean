import MasonBilateralActual1625
import MasonSignedMultiplication1625
import MasonCompactDomain1540
set_option autoImplicit false
namespace CoefficientPole.MasonBilateralReduced
open MasonExternalSparse (Packet)
open StockSparseBasis (Entry taggedProduct)
open MasonWeightedPacket (tagResult)
open MasonBilateralActual (tags actual)
open MasonOuterWeightedActual (Positive)
open IntegerRowArithmetic (product scale scale_coeff)
open MasonSignedContentReadout (signed)
open ListDegree (coefficients)
open PairArithmetic (zeroTimes)

theorem exact {p q : List Int} {es fs : List Entry} (P : Packet p es) (Q : Packet q fs)
    (A : Positive es) (B : Positive fs) (k : Nat) :
    coefficients (product p q) k =
      coefficients (scale (signed p*signed q) (taggedProduct (tagResult (tags P Q)))) k := by
  obtain ⟨O,h,E⟩ := actual P Q A B
  have z := O.identity k
  rw [E,MasonSignedMultiplication.signed_mul] at z
  exact z

private theorem live_stock {p q : List Int} {es fs : List Entry} (P : Packet p es) (Q : Packet q fs)
    (A : Positive es) (B : Positive fs) : signed p*signed q≠0 := by
  obtain ⟨O,h,_⟩ := actual P Q A B
  obtain ⟨k,nz⟩ := MasonCompactDomain.source_live h
  intro z
  have E := exact P Q A B k
  rw [scale_coeff,z,zeroTimes] at E
  exact nz E

/-- The same actual product entries have a sparse certificate with
    denominator stock 1 and exact signed numerator stock, regardless of
    both inputs' original (possibly unreduced) certificate ratios. -/
def packet {p q : List Int} {es fs : List Entry} (P : Packet p es) (Q : Packet q fs)
    (A : Positive es) (B : Positive fs) : Packet (product p q) (tagResult (tags P Q)) :=
  let T := MasonBilateralActual.packet P Q
  ⟨T.positivePrimitive,T.squarefreeRows,T.pairwiseRows,1,signed p*signed q,by decide,
    live_stock P Q A B,fun k => (scale_coeff _ _ _).trans ((Int.one_mul _).trans (exact P Q A B k))⟩

theorem reported_stocks {p q : List Int} {es fs : List Entry} (P : Packet p es) (Q : Packet q fs)
    (A : Positive es) (B : Positive fs) :
     ((packet P Q A B).l,(packet P Q A B).r) = (1,signed p*signed q) := rfl

#print axioms exact
#print axioms packet
#print axioms reported_stocks
end CoefficientPole.MasonBilateralReduced
