import MasonNatLattice1705
import MasonTotalGcdMeasures1650
set_option autoImplicit false
namespace CoefficientPole.MasonTotalContentDistributive
open StockPolynomialContent (content)

abbrev G (p q : List Int) := (MasonIntegralGcdTotal.compute p q).row
abbrev L (p q : List Int) := (MasonIntegralLcmTotal.compute p q).row

/-- The signed-integer polynomial implementations give exactly the same
    coefficient gcd on the two nested routes, even for zero aliases. -/
theorem meet_content (a b c : List Int) :
    content (G a (L b c))=content (L (G a b) (G a c)) := by
  change content (MasonIntegralGcdTotal.compute a (L b c)).row =
    content (MasonIntegralLcmTotal.compute (G a b) (G a c)).row
  rw [MasonTotalGcdMeasures.content_exact,MasonTotalLcmMeasures.content_exact,
    MasonTotalLcmMeasures.content_exact,MasonTotalGcdMeasures.content_exact,
    MasonTotalGcdMeasures.content_exact]
  exact MasonNatLattice.meet _ _ _

theorem join_content (a b c : List Int) :
    content (L a (G b c))=content (G (L a b) (L a c)) := by
  change content (MasonIntegralLcmTotal.compute a (G b c)).row =
    content (MasonIntegralGcdTotal.compute (L a b) (L a c)).row
  rw [MasonTotalLcmMeasures.content_exact,MasonTotalGcdMeasures.content_exact,
    MasonTotalGcdMeasures.content_exact,MasonTotalLcmMeasures.content_exact,
    MasonTotalLcmMeasures.content_exact]
  exact MasonNatLattice.join _ _ _

#print axioms meet_content
#print axioms join_content
end CoefficientPole.MasonTotalContentDistributive
