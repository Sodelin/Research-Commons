import MasonSparseRadicalRead1700
set_option autoImplicit false
namespace CoefficientPole.MasonSparseSupportCheck
open MasonSparseRadicalRead (read weight degree strict sparseRel)
open MasonRawRadical (quotient)
open ListDegree (coefficients)
open IntegerRowArithmetic (product)
open IntegerDegree (Degree)
open StockSquarefree (Squarefree)
open MasonCompactReport (Output)
open StockPolynomialPacking (Divides)
open MasonActualLayers (moveDivisor)
open DerivativeQuotient (inheritBezoutClean)
open MasonStripScale (flip)

private def sparseDivisor {p : List Int} {O : Output p} (P : MasonCompactReport.compute p=some O) :
    Divides (read O.entries) (quotient p) :=
  moveDivisor (sparseRel P) (StockEuclideanTransfer.self _)

structure Report (a b c : List Int) where
  proof : MasonRawRadical.Output a b c
  ra : Output a
  rb : Output b
  rc : Output c
  actualA : MasonCompactReport.compute a=some ra
  actualB : MasonCompactReport.compute b=some rb
  actualC : MasonCompactReport.compute c=some rc
  degreeExact : Degree (coefficients (product (product (read ra.entries) (read rb.entries)) (read rc.entries)))
    (weight ra.entries+weight rb.entries+weight rc.entries)
  squarefree : Squarefree (product (product (read ra.entries) (read rb.entries)) (read rc.entries))
  strictBounds : let w := weight ra.entries+weight rb.entries+weight rc.entries
    proof.original.da.source<w ∧ proof.original.db.source<w ∧ proof.original.dc.source<w

def augment {a b c : List Int} (O : MasonRawRadical.Output a b c) : Report a b c := by
  let A := MasonCompactDomain.verified ⟨O.original.da.source,O.original.da.sourceExact.2⟩
  let B := MasonCompactDomain.verified ⟨O.original.db.source,O.original.db.sourceExact.2⟩
  let C := MasonCompactDomain.verified ⟨O.original.dc.source,O.original.dc.sourceExact.2⟩
  let ad := sparseDivisor A.2
  let bd := sparseDivisor B.2
  let cd := sparseDivisor C.2
  let ab := inheritBezoutClean ad bd O.ab
  let ac := inheritBezoutClean ad cd O.ac
  let bc := inheritBezoutClean bd cd O.bc
  let af := StockRosterSquarefree.squarefree_rel (flip (sparseRel A.2)) O.aSquarefree
  let bf := StockRosterSquarefree.squarefree_rel (flip (sparseRel B.2)) O.bSquarefree
  let cf := StockRosterSquarefree.squarefree_rel (flip (sparseRel C.2)) O.cSquarefree
  let da := degree _ (MasonActualMergeAdapter.packet A.2).positivePrimitive
  let db := degree _ (MasonActualMergeAdapter.packet B.2).positivePrimitive
  let dc := degree _ (MasonActualMergeAdapter.packet C.2).positivePrimitive
  exact ⟨O,A.1,B.1,C.1,A.2,B.2,C.2,
    FiniteFactorDegrees.product_degree (FiniteFactorDegrees.product_degree da db) dc,
    StockSquarefree.product_squarefree
      (StockSquarefree.product_squarefree af bf (StockSquarefree.clean_guard ab)) cf
      (StockSquarefree.clean_guard (RationalLinearBezout.product_left ac bc)),
    strict O.original A.2 B.2 C.2⟩

def compute (a b c : List Int) : Option (Report a b c) :=
  (MasonRawRadical.check a b c).map augment

theorem unchanged (a b c : List Int) :
    (compute a b c).map Report.proof=MasonRawRadical.check a b c := by
  unfold compute
  cases MasonRawRadical.check a b c <;> rfl

def support {a b c : List Int} (P : Report a b c) : Nat :=
    weight P.ra.entries+weight P.rb.entries+weight P.rc.entries

#print axioms augment
#print axioms compute
#print axioms unchanged
end CoefficientPole.MasonSparseSupportCheck
