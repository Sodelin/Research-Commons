import FamilyRegistry0805

namespace FamilyRegistryExamples0805
open BlindB9T5

@[family_bridge] theorem evalBridge (x y : Tree) :
    J x y ↔ BlindK7Q3.J (readT x) (readT y) := BlindB9T5.bridge x y

@[family_bridge] theorem binaryBridge (x y : Tree) :
    J x y ↔ LabBits.compute (readT x) = LabBits.compute (readT y) := LabBits.binaryB x y

theorem binaryAssoc (x y z : Tree) :
    LabBits.compute (readT (.P (.P x y) z)) =
    LabBits.compute (readT (.P x (.P y z))) := by family_route

theorem refusesScopeMismatch :
    ¬ RewriteTransport0720.Cert (.a .z (.v 0)) (.v 0) := by
  fail_if_success family_route
  exact RewriteTransport0720.rejects_open_left_identity

#print axioms binaryAssoc
#print axioms refusesScopeMismatch
end FamilyRegistryExamples0805
