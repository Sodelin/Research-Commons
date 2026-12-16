import LogInverseIdentification0340
import LogInverseRounded0340
set_option autoImplicit false
namespace CoefficientPole.DeductiveEuler0340
open ModulusZone (Value)
open MovingWindow (atom)
open CutAudit (lt)
open CutHost (Point less rat)
open LogInverseCut0340 (below above inverse)
open LogInverseLocated0340 (interior)
open LogInverseRounded0340 (interior)
local notation "R" => LogInverseRounded0340.interior

/-- This construction uses inverse height one of the reciprocal integral.
    No exponential, Euler constant, or logarithm is taken as input. -/
def e : Point := inverse LogInverseLocated0340.interior R

theorem rationalBelow {x : Value} (X : lt (atom 1) x) :
    less (rat x) e ↔ below x :=
  LogInverseIdentification0340.fromBelow R X

theorem rationalAbove {x : Value} (X : lt (atom 1) x) :
    less e (rat x) ↔ above x :=
  LogInverseIdentification0340.fromAbove R X

theorem twoThree : less (rat (atom 2)) e ∧ less e (rat (atom 3)) :=
  LogInverseIdentification0340.twoThree R

theorem unique (Y : Point)
    (L : ∀ x, lt (atom 1) x → (less (rat x) Y ↔ below x))
    (U : ∀ x, lt (atom 1) x → (less Y (rat x) ↔ above x)) : CutHost.Same e Y :=
  LogInverseIdentification0340.unique R Y L U

#print axioms e
#print axioms rationalBelow
#print axioms rationalAbove
#print axioms twoThree
#print axioms unique
end CoefficientPole.DeductiveEuler0340
