import TypedComputedController1945
import PositiveHornerGuard1855
set_option autoImplicit false
namespace CoefficientPole.FastController
open ModulusZone (Value)
open WindowSlope (le)
open SignedOrderCore
open MovingWindow (atom)
open RationalProgram (eval)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open MasonRawMultiplicityBasis (Basis)
open TypedGridController (Result Cert)
open ExecutableLeafScan (crossing)

private def nonneg (xs : List Value) : Bool := xs.all (fun x=>decide (0≤x.v))

private theorem nonneg_sound {xs : List Value} (H : nonneg xs = true) :
    ∀ x ∈ xs, 0≤x.v := by
  intro x X
  exact of_decide_eq_true ((List.all_eq_true.mp H) x X)

/-- Prove a guard before allocating any mesh for nonnegative Horner
coefficients with a strictly positive constant. -/
def fastPositive (p : Row) (a b : Value) (ab : le a b) :
    Option {u : Unit // GuardRootDichotomy.Guard p a b} :=
  match E : coefficients p with
  | [] => none
  | c::cs =>
    if H : 0≤a.v ∧ 0<c.v ∧ nonneg cs = true then
      some ⟨(), by
        unfold GuardRootDichotomy.Guard
        rw [E]
        exact PositiveHornerGuard.auto_verify c cs ab H.1 H.2.1 (nonneg_sound H.2.2)⟩
    else none

def run {p : Row} (B : Basis p.num) (a b : Value) (ab : le a b) :
    {r : Result // Cert B a b r} :=
  match fastPositive p a b ab with
  | some G => ⟨.guard,G.property⟩
  | none =>
    if H : crossing (FiniteSquarefreeDecision.form B) a b then
      ⟨.bracket a b,⟨refl _,ab⟩,⟨ab,refl _⟩,ab,H⟩
    else TypedComputedController.run B a b ab

#print axioms fastPositive
#print axioms run
end CoefficientPole.FastController
