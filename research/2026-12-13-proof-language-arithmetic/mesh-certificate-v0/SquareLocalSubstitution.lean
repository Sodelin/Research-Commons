import SquareBoundedSubstitution
set_option autoImplicit false
namespace SquareLocalSubstitution
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open SquareTaggedTransport (sq)
open RationalSquareObstruction (squarePulled)
open SquareBoundedSubstitution (Amplitude)
open MovingWindow (atom)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open RealLinear (mul)
open EndpointMotion (add)
open OrientedCut (neg)
open OptionalTailBudget (AbsAtMost)
open FiniteIntervalBounds (Bounded)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
open Spike.Stack (transV)
variable {G : Graph} {B : Int} {a b t w : Value}

theorem cell_error (hB : 0≤B) (wB : Bounded B w)
    (ab : lt a b) (at' : le a t) (tb : le t b) :
    AbsAtMost (area a b (mul (add b (neg a)) (atom B)))
      (area a b (SquareCellIdentity.defect a b t w)) := by
  obtain ⟨a',b'⟩ := SquareBoundedSubstitution.defect_abs hB wB ab at' tb
  have s : Spike.Stack.Twin.Secant.Strip.Survey.Directed.Sign neg := .inr rfl
  have e := Spike.Stack.Twin.Secant.Strip.Survey.Directed.Sign.weight s a b
    (SquareCellIdentity.defect a b t w)
  exact ⟨Spike.Stack.Twin.Secant.Strip.increase ab a',
    e.symm ▸ Spike.Stack.Twin.Secant.Strip.increase ab b'⟩

theorem rational_subinterval (hB : 0≤B) (h : Amplitude G B)
    (g : Integrates G (atom 1) (atom 4)) (ha : le (atom 1) a)
    (ab : lt a b) (hb : le b (atom 2)) :
    Agree (ordinary (squarePulled G) a b) (ordinary G (sq a) (sq b)) := by
  have hb' := transV ha (weak ab)
  have ha' : le (atom 1) (sq a) := SquareTaggedTransport.square_le (refl _) ha
  have hb'' : le (sq b) (atom 4) := SquareTaggedTransport.square_le hb' hb
  have pa : 0<a.v := by
    change 1*a.d ≤ a.v*1 at ha
    rw [Int.one_mul,timesComm a.v 1,Int.one_mul] at ha
    exact tri a.pos ha
  have hs : lt (sq a) (sq b) := StrictSquareWindow.strictly_increasing pa ab
  have i := (IntrinsicNamedAddition.restrict g ha' hs hb'').1
  exact SquareTagIntegration.agree_match (MixedCriterion.law i.2)
    (SquareTagIntegration.matching (SquareBoundedSubstitution.cofinal hB h) ha hb ab)

#print axioms cell_error
#print axioms rational_subinterval
end SquareLocalSubstitution
