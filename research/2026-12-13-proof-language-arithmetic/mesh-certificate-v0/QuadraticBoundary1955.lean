import CompactQuadraticAlias1950
set_option autoImplicit false
namespace CoefficientPole.QuadraticBoundary
open RationalProgram (Form eval verify)
open MovingWindow (atom)
def horner : Form := QuotientPacket.expression [atom 1,atom 0,atom 1]

/-- Nonnegative coefficients with positive constant are not enough
if the window includes negative arguments. -/
theorem negative_window :
    PoleFixture.In (atom (-2)) (atom 0) (atom (-1)) ∧
    (eval (QuotientPacket.expression [atom 1,atom 1]) (atom (-1))).v = 0 :=
  ⟨⟨by decide,by decide⟩,rfl⟩

#eval verify (atom 0) (atom 2) CompactQuadratic.actual.mesh (.recip 2 horner)
#eval verify (atom 0) (atom 2) FastPositiveQuadratic.quadratic.mesh (.recip 2 horner)
#print axioms negative_window
end CoefficientPole.QuadraticBoundary
