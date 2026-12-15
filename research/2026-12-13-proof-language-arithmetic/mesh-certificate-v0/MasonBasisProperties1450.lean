import MasonNormalizedBasis1445
set_option autoImplicit false
namespace CoefficientPole.MasonBasisProperties
open MasonRawMultiplicityBasis (Basis)
open MasonNormalizedBasis (canonicalRow canonicalStocks positiveStocks)
open MasonBasisRestock (normalize chooseRows)
open ListDegree (coefficients diffList last_exact)
open IntegerDegree (Degree)
open StockSquarefree (Squarefree)
open StockPolynomialContent (content)

structure Compact (r : List Int) where
  degree : Nat
  exact : Degree (coefficients r) degree
  tight : r.length=degree+1
  lead : 0<coefficients r degree
  primitive : content r=1

def proofs (ps : List (List Int)) (S : ∀ r,r∈ps → Squarefree r) :
    MasonNestedPairwise.Each Compact (chooseRows canonicalStocks ps S).1 :=
  match ps with
  | [] => .nil
  | p::ps =>
    let B := IntegerPseudoEuclid.constant_bezout p (diffList p)
      ((last_exact _ _).mp (S p (.head _)))
    let n := canonicalRow p (MasonRosterDegrees.base_live B)
    .cons ⟨n.index,n.degree,n.tight,n.positive,n.primitiveContent⟩
      (proofs ps (fun q e=>S q (.tail _ e)))

theorem requested {p : List Int} (B : Basis p) :
    Nonempty (MasonNestedPairwise.Each Compact (normalize canonicalStocks B).rows) :=
  ⟨proofs B.rows B.squarefree⟩

theorem positive_keeps {p : List Int} (B : Basis p) : (positiveStocks B).rows=B.rows := by
  unfold positiveStocks
  split <;> rfl

/-- All actual emitted factors satisfy positive-leading, tight, content-one
    certificates, even after reducing their common recombination stock. -/
theorem actual_compact {p : List Int} {B : Basis p}
    (h : MasonNormalizedBasis.compute p=some B) :
    Nonempty (MasonNestedPairwise.Each Compact B.rows) := by
  unfold MasonNormalizedBasis.compute at h
  cases e : MasonRawMultiplicityBasis.compute p with
  | none =>
    rw [e] at h
    cases h
  | some original =>
    rw [e] at h
    have E := Option.some.inj h
    rw [←E,positive_keeps,MasonStockRatioReduce.keep_rows]
    exact requested original

#print axioms proofs
#print axioms requested
#print axioms actual_compact
end CoefficientPole.MasonBasisProperties
