import FamilyDistinctionFlatIntegration0750
set_option maxHeartbeats 200000

namespace FamilyRouteAudit0755
open BlindB9T5

theorem known (x y : Tree) :
   J x y ↔ LabBits.compute (readT x) = LabBits.compute (readT y) := by exact?

theorem distinction :
   (∀ n, RewriteTransport0720.Cert (.a .z (RewriteTransport0720.tally n)) (RewriteTransport0720.tally n)) ∧
   ¬ RewriteTransport0720.Cert (.a .z (.v 0)) (.v 0) := by exact?

theorem reuse_associativity (x y z : Tree) :
   LabBits.compute (readT (.P (.P x y) z)) = LabBits.compute (readT (.P x (.P y z))) := by
  fail_if_success exact?
  exact FamilyDistinction0750.derivedBinaryRoute.preserve (_, _) True.intro (BlindB9T5.assoc x y z)

theorem reuse_direct (x y z : Tree) :
   LabBits.compute (readT (.P (.P x y) z)) = LabBits.compute (readT (.P x (.P y z))) := by
  apply (LabBits.binaryB _ _).mp
  exact?

#print axioms known
#print axioms distinction
#print axioms reuse_associativity
#print axioms reuse_direct
end FamilyRouteAudit0755
