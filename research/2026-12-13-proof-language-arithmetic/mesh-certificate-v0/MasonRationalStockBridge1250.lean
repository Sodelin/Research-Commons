import MasonStockPacking1250
import MasonRationalFactorAlias
set_option autoImplicit false
namespace CoefficientPole.RationalStockBridge
open RationalSynthetic ListDegree
open StockPolynomialPacking (Divides)
def from_root (d n : Int) (p : List Int) (dn : d≠0) (h : CrossRoot d n p) :
    Divides (factorRow d n) p :=
  ⟨(clear d p).1,stock_live d p dn,cofactor d n p,exact_scale_factor_coeff d n p h⟩

theorem iff_stock (d n : Int) (p : List Int) (dn : d≠0) :
    CrossRoot d n p ↔ Nonempty (Divides (factorRow d n) p) := by
  constructor
  · intro h; exact ⟨from_root d n p dn h⟩
  · rintro ⟨h⟩
    exact factor_converse_coeff d n h.stock dn h.live p h.q h.exact

#print axioms from_root
#print axioms iff_stock
end CoefficientPole.RationalStockBridge
