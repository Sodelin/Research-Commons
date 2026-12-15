import MasonCanonicalUnique1450
import MasonBasisProperties1450
set_option autoImplicit false
namespace CoefficientPole.MasonBasisRowsEqual
open MasonRawMultiplicityBasis (Basis)
open MasonBasisRestock (Rows chooseRows normalize)
open MasonNormalizedBasis (canonicalRow canonicalStocks positiveStocks)
open MasonCanonicalUnique (computed_unique)
open StockSquarefree (Squarefree)
open ListDegree (last_exact diffList)
open MasonRosterDegrees (base_live)
open IntegerPseudoEuclid (constant_bezout)

theorem choose_equal {p q : List (List Int)} (R : Rows p q)
    (a : ∀ r,r∈p → Squarefree r) (b : ∀ r,r∈q → Squarefree r) :
    (chooseRows canonicalStocks p a).1 = (chooseRows canonicalStocks q b).1 := by
  induction R with
  | nil => rfl
  | @cons p q ps qs h T ih =>
    let A := base_live (constant_bezout p (diffList p) ((last_exact _ _).mp (a p (.head _))))
    let B := base_live (constant_bezout q (diffList q) ((last_exact _ _).mp (b q (.head _))))
    change (canonicalRow p A).row :: (chooseRows canonicalStocks ps (fun r e=>a r (.tail _ e))).1 =
      (canonicalRow q B).row :: (chooseRows canonicalStocks qs (fun r e=>b r (.tail _ e))).1
    rw [computed_unique A B h,ih]

theorem normalized_basis_equal {p q : List Int} (A : Basis p) (B : Basis q)
    (R : Rows A.rows B.rows) :
    (normalize canonicalStocks A).rows = (normalize canonicalStocks B).rows :=
  choose_equal R A.squarefree B.squarefree

theorem finalized_rows_equal {p q : List Int} (A : Basis p) (B : Basis q)
    (R : Rows A.rows B.rows) :
    (positiveStocks (MasonStockRatioReduce.reduce (normalize canonicalStocks A))).rows =
      (positiveStocks (MasonStockRatioReduce.reduce (normalize canonicalStocks B))).rows := by
  rw [MasonBasisProperties.positive_keeps,MasonBasisProperties.positive_keeps,
    MasonStockRatioReduce.keep_rows,MasonStockRatioReduce.keep_rows]
  exact normalized_basis_equal A B R

theorem actual_computed {p q : List Int} {A : Basis p} {B : Basis q}
    (e : MasonRawMultiplicityBasis.compute p=some A)
    (f : MasonRawMultiplicityBasis.compute q=some B) (R : Rows A.rows B.rows) :
    (MasonNormalizedBasis.compute p).map (fun C=>C.rows) =
      (MasonNormalizedBasis.compute q).map (fun C=>C.rows) := by
  unfold MasonNormalizedBasis.compute
  rw [e,f]
  exact congrArg some (finalized_rows_equal A B R)

#print axioms choose_equal
#print axioms normalized_basis_equal
#print axioms finalized_rows_equal
#print axioms actual_computed
end CoefficientPole.MasonBasisRowsEqual
