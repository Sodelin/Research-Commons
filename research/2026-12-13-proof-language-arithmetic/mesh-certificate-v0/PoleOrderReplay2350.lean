import PoleDerivativeSign2350
import ReductionOrderFixture2350
set_option autoImplicit false
set_option maxRecDepth 10000
namespace CoefficientPole.PoleOrderReplay2350
open HigherPoleAudit2330 (cube partly deleted)
open ReductionOrderFixture2350 (a b t I)
open MovingWindow (atom)
open NamedGraph (constant)
open CancelledHoleAudit2325 (oldDen)
private def Q : IntegerPseudoEuclid.Live cube.num := ⟨3,by decide⟩

theorem noPoleAfterFullCancellation :
    ¬NamedRootUniquenessInterface2225.RootAt (RationalReduction2325.residualDen deleted) a b (constant t) :=
  ReductionOrderFixture2350.completeHoleOrder.2

theorem exactOneOrder (n : Nat)
    (H : ResidualPoleOrderCatalog2350.PoleOrder partly a b (constant t) n) :
    n=2 :=
  IntrinsicRootOrder2320.unique H.2.2.1 ReductionOrderFixture2350.residualOrder

#eval (ResidualPoleOrderCatalog2350.display oldDen cube Q a b (by decide)).map Prod.fst
#eval (ResidualPoleOrderCatalog2350.display cube cube Q a b (by decide)).map Prod.fst
#print axioms noPoleAfterFullCancellation
#print axioms exactOneOrder
end CoefficientPole.PoleOrderReplay2350
