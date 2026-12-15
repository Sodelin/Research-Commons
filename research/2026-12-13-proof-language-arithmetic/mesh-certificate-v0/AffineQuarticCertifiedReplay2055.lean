import AffineQuarticPackedFixture2055
import BernsteinMaterialized2055
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace CoefficientPole.AffineQuarticCertifiedReplay
open AffineQuarticPackedFixture (ctrlList)
open BernsteinMaterialized (run)
theorem full :
    run 5 491520 289910784000 ctrlList 9=false ∧
    run 5 491520 289910784000 ctrlList 10=true := by decide
theorem half :
    run 5 245760 289910784000 ctrlList 8=false ∧
    run 5 245760 289910784000 ctrlList 9=true := by decide
#print axioms full
#print axioms half
end CoefficientPole.AffineQuarticCertifiedReplay
