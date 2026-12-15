import MasonTotalLcmAlgebra1655
import MasonTotalGcdAlgebra1655
set_option autoImplicit false
namespace CoefficientPole.MasonTotalAbsorption
open MasonTotalLcmAlgebra (Normalized normalized equivalent lcm)
open MasonIntegralGcdTotal (associate trans)
open ListDegree (coefficients lastDegree last_exact last_spec)
open IntegerRowArithmetic (scale scale_coeff)
open MasonGaussSigned (PosLead)

theorem associate_normalized (p : List Int) : Normalized (associate p).row :=
  MasonTotalGcdAlgebra.associate_normalized p

theorem lcm_absorbs_gcd (p q : List Int) (k : Nat) :
    coefficients (lcm (MasonIntegralGcdTotal.compute p q).row p) k=coefficients (associate p).row k := by
  let G := MasonIntegralGcdTotal.compute p q
  let L := MasonIntegralLcmTotal.compute G.row p
  let P := associate p
  exact equivalent (normalized G.row p) (associate_normalized p)
    (L.least (trans G.left P.forward) P.forward)
    (trans P.backward L.right) k

theorem lcm_idempotent (p : List Int) (k : Nat) :
    coefficients (lcm p p) k=coefficients (associate p).row k := by
  let L := MasonIntegralLcmTotal.compute p p
  let P := associate p
  exact equivalent (normalized p p) (associate_normalized p)
    (L.least P.forward P.forward) (trans P.backward L.right) k

theorem gcd_absorbs_lcm (p q : List Int) (k : Nat) :
    let L := MasonIntegralLcmTotal.compute p q
    let G := MasonIntegralGcdTotal.compute p L.row
    coefficients G.row k=coefficients (associate p).row k := by
  let L := MasonIntegralLcmTotal.compute p q
  let G := MasonIntegralGcdTotal.compute p L.row
  let P := associate p
  exact equivalent (MasonTotalGcdAlgebra.normalized p L.row) (associate_normalized p)
    (trans G.left P.forward)
    (G.greatest P.backward (trans P.backward L.left)) k

#print axioms gcd_absorbs_lcm
#print axioms associate_normalized
#print axioms lcm_absorbs_gcd
#print axioms lcm_idempotent
end CoefficientPole.MasonTotalAbsorption
