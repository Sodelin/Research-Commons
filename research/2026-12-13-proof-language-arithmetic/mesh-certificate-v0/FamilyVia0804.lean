import FamilyRuleDeltaFlatIntegration0802

/-- First native prototype for the binary closed-equation interface. The caller names
a checked two-argument iff bridge. Lean checks both the bridge and all open goals. -/
syntax "family_via " ident : tactic
macro_rules
  | `(tactic| family_via $bridge:ident) =>
    `(tactic| first
      | (apply ($bridge _ _).mp <;> exact?)
      | (apply ($bridge _ _).mpr <;> exact?))

namespace FamilyVia0804
open BlindB9T5

theorem binaryAssoc (x y z : Tree) :
    LabBits.compute (readT (.P (.P x y) z)) =
    LabBits.compute (readT (.P x (.P y z))) := by
  family_via LabBits.binaryB

theorem bareToEvaluator (x y : Tree) (h : J x y) :
    BlindK7Q3.J (readT x) (readT y) := by
  family_via BlindB9T5.bridge

theorem noPermissionFromClosedBridge :
    ¬ RewriteTransport0720.Cert (.a .z (.v 0)) (.v 0) := by
  fail_if_success family_via LabBits.binaryB
  exact RewriteTransport0720.rejects_open_left_identity

#print axioms binaryAssoc
#print axioms bareToEvaluator
#print axioms noPermissionFromClosedBridge
end FamilyVia0804
