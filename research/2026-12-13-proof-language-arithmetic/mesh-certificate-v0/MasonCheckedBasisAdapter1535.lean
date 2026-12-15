import MasonIndependentCanonicalClient1530
import MasonAutomaticPrimitive1450
set_option autoImplicit false
namespace CoefficientPole.MasonCheckedBasisAdapter
open MasonRawMultiplicityBasis (Basis)
open MasonNestedPairwise (Each)
open MasonBasisProperties (Compact)
open MasonAutomaticPrimitive (Checked)
open MasonBasisRestock (Rows chooseRows normalize inherit_coprime)
open MasonNormalizedBasis (canonicalStocks)
open MasonStripScale (Rel flip)
open StockSquarefree (Squarefree)
open StockPolynomialPacking (Bezout)
open MasonIndependentCanonicalClient (stocks stock_readout actual_unique independent_identity)
open StockSparseBasis (compact taggedProduct)
open MasonSignedContentReadout (signed)
open ListDegree (coefficients)
open IntegerRowArithmetic (scale)

theorem squarefree_iff {p q : List Int} (R : Rel p q) :
    Squarefree p ↔ Squarefree q :=
  ⟨StockRosterSquarefree.squarefree_rel (flip R),StockRosterSquarefree.squarefree_rel R⟩

theorem bezout_iff {p q a b : List Int} (P : Rel p q) (A : Rel a b) :
    Nonempty (Bezout p a) ↔ Nonempty (Bezout q b) :=
  ⟨fun ⟨h⟩=>⟨inherit_coprime P A h⟩,fun ⟨h⟩=>⟨inherit_coprime (flip P) (flip A) h⟩⟩

abbrev rawNormal {p : List Int} (B : Basis p) : Basis p := normalize canonicalStocks B
abbrev canonicalize {p : List Int} (B : Basis p) : Basis p := stocks (rawNormal B)

def rows_witness {p : List Int} (B : Basis p) : Rows B.rows (canonicalize B).rows := by
  rw [MasonIndependentCanonicalClient.same_rows]
  exact (chooseRows canonicalStocks B.rows B.squarefree).2

def compact_witness {p : List Int} (B : Basis p) : Each Compact (canonicalize B).rows := by
  rw [MasonIndependentCanonicalClient.same_rows]
  exact MasonBasisProperties.proofs B.rows B.squarefree

structure Audit {p : List Int} (B : Basis p) where
  canonical : Basis p
  rowRelation : Rows B.rows canonical.rows
  normal : Each Compact canonical.rows
  packets : Each Checked canonical.rows
  denominator : canonical.l=1
  signedContent : canonical.r=signed p

/-- Any checked basis (with no normalized rows or reduced stock input)
    yields auditable normalized rows and the canonical signed scalar. -/
def audit {p : List Int} (B : Basis p) : Audit B := by
  let N := rawNormal B
  let C : Each Compact N.rows := MasonBasisProperties.proofs B.rows B.squarefree
  let w := stock_readout N C
  exact ⟨canonicalize B,rows_witness B,compact_witness B,
    MasonAutomaticPrimitive.all (compact_witness B),w.1,w.2.1⟩

theorem raw_agrees {p : List Int} (B : Basis p) :
    ∃ out : MasonCompactReport.Output p, MasonCompactReport.compute p=some out ∧
      out.entries=compact 1 (audit B).canonical.rows :=
  actual_unique (canonicalize B) (compact_witness B)

theorem exact_sparse {p : List Int} (B : Basis p) (k : Nat) :
    coefficients p k =
      coefficients (scale (signed p) (taggedProduct (compact 1 (audit B).canonical.rows))) k :=
  independent_identity (canonicalize B) (compact_witness B) k

#print axioms squarefree_iff
#print axioms bezout_iff
#print axioms audit
#print axioms raw_agrees
#print axioms exact_sparse
end CoefficientPole.MasonCheckedBasisAdapter

