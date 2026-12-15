import MasonDisjointCanonical1555
import MasonAutomaticPrimitive1450
import MasonQuotientRestock1500
set_option autoImplicit false
namespace CoefficientPole.MasonOverlapSplit
open MasonIndependentRoster (Row)
open StockPolynomialPacking (Divides Bezout)
open StockSquarefree (Squarefree clean_guard)
open IntegerPseudoEuclid (combine Live)
open ListDegree (coefficients diffList)
open IntegerRowArithmetic (scale product scale_eval product_eval eval_identifies scale_coeff)
open IntegerSynthetic (eval)
open IntegerVanishing (product_nonzero)
open PolynomialPowerWronskian (power)
open PairArithmetic SignedOrderCore
open MasonBasisProperties (Compact)
open MasonStripScale (Rel flip)
open MasonStripRunScale (trans)

structure Raw (p q : Row) where
  dl : Divides (combine p q).row p
  dr : Divides (combine p q).row q
  gcdFree : Squarefree (combine p q).row
  leftFree : Squarefree dl.q
  rightFree : Squarefree dr.q
  gcdLeft : Bezout (combine p q).row dl.q
  gcdRight : Bezout (combine p q).row dr.q
  leftRight : Bezout dl.q dr.q
  greatest : ∀ {d : Row},Divides d p → Divides d q → Divides d (combine p q).row

def raw (p q : Row) (P : Squarefree p) (Q : Squarefree q) : Raw p q := by
  let T := ActualStockGcd.common_receipts p q
  have hp := MasonRosterDegrees.base_live
    (IntegerPseudoEuclid.constant_bezout p (diffList p) ((ListDegree.last_exact _ _).mp P))
  refine ⟨T.1,T.2,clean_guard (StockNestedDifference.factorWitness T.1 P),
    clean_guard (StockNestedDifference.factorWitness (MasonSquarefreeSplit.swapped T.1) P),
    clean_guard (StockNestedDifference.factorWitness (MasonSquarefreeSplit.swapped T.2) Q),
    MasonSquarefreeSplit.split_coprime T.1 P,MasonSquarefreeSplit.split_coprime T.2 Q,
    StockComputedCofactors.cofactors p q (.inl hp),
    fun L R=>ActualStockGcd.greatest_receipt L R⟩

private theorem unit_eval (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

/-- The common actual factor incurs sum multiplicity two for the literal
    input product, and the two observed quotient rows incur one each. -/
theorem raw_product {p q : Row} (R : Raw p q) :
    ∀ k,coefficients (scale (R.dl.stock*R.dr.stock) (product p q)) k =
      coefficients (product (power (combine p q).row 2) (product R.dl.q R.dr.q)) k := by
  apply eval_identifies
  intro x
  have l := FinitePolynomialPacking.eval_identical _ _ R.dl.exact x
  have r := FinitePolynomialPacking.eval_identical _ _ R.dr.exact x
  rw [scale_eval,product_eval] at l r
  rw [scale_eval,product_eval,product_eval,product_eval,grid,l,r,grid]
  change _ = eval x (product (combine p q).row (product (combine p q).row [1])) * _
  rw [product_eval,product_eval,unit_eval,timesComm _ 1,Int.one_mul]

private def fromDiv {g p : Row} (D : Divides g p) : Rel p (product g D.q) :=
  ⟨D.stock,1,D.live,by decide,fun k=>(scale_coeff _ _ _).symm.trans
     ((D.exact k).trans (Int.one_mul _).symm)⟩

private def compactOf {p : Row} (C : MasonNormalizedBasis.CanonicalRow p) : Compact C.row :=
  ⟨C.index,C.degree,C.tight,C.positive,C.primitiveContent⟩

structure Split (p q : Row) where
  g : Row
  l : Row
  r : Row
  gc : Compact g
  lc : Compact l
  rc : Compact r
  gcdFree : Squarefree g
  leftFree : Squarefree l
  rightFree : Squarefree r
  gcdLeft : Bezout g l
  gcdRight : Bezout g r
  leftRight : Bezout l r
  exactLeft : p=product g l
  exactRight : q=product g r
  actualGcdStock : Rel (combine p q).row g

/-- Canonical positive primitive inputs split *literally*, not just up
    to a stock. This computes the three parts rather than requesting them. -/
def canonical (p q : Row) (P : Squarefree p) (Q : Squarefree q)
    (CP : Compact p) (CQ : Compact q) : Split p q := by
  let T := raw p q P Q
  let lp : Live p := ⟨CP.degree,CP.exact.2⟩
  let rp : Live q := ⟨CQ.degree,CQ.exact.2⟩
  let A := StockQuotientDegree.recover T.dl lp
  let B := StockQuotientDegree.recover T.dr rp
  let G := MasonNormalizedBasis.canonicalRow (combine p q).row ⟨A.divisor,A.divisorExact.2⟩
  let L := MasonNormalizedBasis.canonicalRow T.dl.q ⟨A.quotient,A.quotientExact.2⟩
  let R := MasonNormalizedBasis.canonicalRow T.dr.q ⟨B.quotient,B.quotientExact.2⟩
  let cg := compactOf G
  let cl := compactOf L
  let cr := compactOf R
  refine ⟨G.row,L.row,R.row,cg,cl,cr,
    StockRosterSquarefree.squarefree_rel (flip G.related) T.gcdFree,StockRosterSquarefree.squarefree_rel (flip L.related) T.leftFree,StockRosterSquarefree.squarefree_rel (flip R.related) T.rightFree,
    MasonBasisRestock.inherit_coprime G.related L.related T.gcdLeft,MasonBasisRestock.inherit_coprime G.related R.related T.gcdRight,MasonBasisRestock.inherit_coprime L.related R.related T.leftRight,
    ?_,?_,G.related⟩
  · exact MasonAutomaticPrimitive.packet_unique CP (MasonDisjointCanonical.compact_product cg cl)
      (trans (fromDiv T.dl) (MasonBasisRestock.productRel G.related L.related))
  · exact MasonAutomaticPrimitive.packet_unique CQ (MasonDisjointCanonical.compact_product cg cr)
      (trans (fromDiv T.dr) (MasonBasisRestock.productRel G.related R.related))

#print axioms raw
#print axioms raw_product
#print axioms canonical
end CoefficientPole.MasonOverlapSplit
