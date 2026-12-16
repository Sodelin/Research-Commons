import ScalarJetTensor0516
set_option autoImplicit false
namespace CoefficientPole.ScalarJetSeparation0516
open CutHost (Point rat sub)
open MovingWindow (atom)
open ProductPoint0405 (point)
open ScalarJetTensor0516 (jet subSelf)
open IntegratingFactor0435 (associate)
open ODEUniformUniqueness0440 (pointComm)
open NormalizedExponentialIVP0435 (oneRight)

def power (K : Point) : Nat → Point
  | 0 => rat (atom 1)
  | n+1 => point (power K n) K

/-- The scalar powers depend only on the column index, not the value,
    primitive, time, or coefficient evaluation path. -/
theorem split (K : Point) (F : Point → Point) (n m : Nat) (T : Point) :
    jet K F (n+m) T = point (jet K F n T) (power K m) := by
  induction m with
  | zero => exact (oneRight _).symm
  | succ m IH =>
    change point (jet K F (n+m) T) K = point (jet K F n T) (point (power K m) K)
    rw [IH,associate]

theorem outer (K : Point) (F : Point → Point) (n : Nat) (T : Point) :
    jet K F n T = point (F T) (power K n) := by
  simpa only [Nat.zero_add,jet] using split K F 0 n T

/-- Any common column shift produces a zero cross minor, even across
    two independent scalar solutions and independently named times.
    The algebraic identity does not require either function to solve
    the ODE; that premise is needed only for identifying these
    multiplicative jets as actual analytic derivatives. -/
theorem crossMinor (K : Point) (F G : Point → Point) (n m r : Nat) (X Y : Point) :
    sub (point (jet K F n X) (jet K G (m+r) Y))
      (point (jet K F (n+r) X) (jet K G m Y)) = rat (atom 0) := by
  rw [split K F n r X, split K G m r Y]
  let f := jet K F n X
  let g := jet K G m Y
  let h := power K r
  have E : point f (point g h) = point (point f h) g := by
    rw [pointComm g h, ←associate]
  change sub (point f (point g h)) (point (point f h) g) = rat (atom 0)
  rw [E,subSelf]

#print axioms split
#print axioms outer
#print axioms crossMinor
end CoefficientPole.ScalarJetSeparation0516
