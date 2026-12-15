import MasonCompactUnique1530
set_option autoImplicit false
namespace CoefficientPole.MasonCompactRecode
open MasonRawMultiplicityBasis (Basis powers)
open MasonStripScale (Rel)
open MasonIndependentRoster (Row)
open IntegerRowArithmetic (scale_coeff)
open ListDegree (coefficients)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)
open MasonBasisProperties (Compact)
open MasonNestedPairwise (Each)
open StockSparseBasis (compact)

/-- Recode only the source. The literal multiplicity rows and every
    squarefree/coprime certificate remain exactly the supplied ones. -/
def source {p q : Row} (e : Rel p q) (B : Basis q) : Basis p := by
  refine ⟨B.rows,B.squarefree,B.pairwise,B.l*e.s,e.t*B.r,
    product_nonzero B.liveL e.ns,product_nonzero e.nt B.liveR,fun k=>?_⟩
  have b : B.l*coefficients q k=B.r*coefficients (powers 1 B.rows) k :=
    (scale_coeff _ _ _).symm.trans ((B.coeff k).trans (scale_coeff _ _ _))
  rw [scale_coeff,scale_coeff,slide B.l e.s,e.eq,switch B.l e.t,b,←slide]

def coefficientsAlias {p q : Row} (h : ∀ k,coefficients p k=coefficients q k) :
    Rel p q :=
  ⟨1,1,by decide,by decide,fun k=>congrArg (1*·) (h k)⟩

/-- Independently certified sparse decompositions are identical even
    when the raw source inputs are different nonzero scalar recodings. -/
theorem across_scalars {p q z : Row} {d h : Nat} (T : StockDerivativeStrip.Trace p d z h)
    (e : Rel p q) (A : Basis p) (B : Basis q)
    (SA : Each Compact A.rows) (SB : Each Compact B.rows) :
    compact 1 A.rows=compact 1 B.rows :=
  MasonCompactUnique.sparse_unique T A (source e B) SA SB

theorem across_aliases {p q z : Row} {d h : Nat} (T : StockDerivativeStrip.Trace p d z h)
    (e : ∀ k,coefficients p k=coefficients q k) (A : Basis p) (B : Basis q)
    (SA : Each Compact A.rows) (SB : Each Compact B.rows) :
    compact 1 A.rows=compact 1 B.rows :=
  across_scalars T (coefficientsAlias e) A B SA SB

#print axioms source
#print axioms coefficientsAlias
#print axioms across_scalars
#print axioms across_aliases
end CoefficientPole.MasonCompactRecode
