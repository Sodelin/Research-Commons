import NamedRootUniquenessInterface2225
import QuadraticSlope2225
import TwoIrrationalFixture2215
set_option autoImplicit false
namespace CoefficientPole.QuadraticIsolatedRoots2225
open ModulusZone (Value)
open BernsteinRawQuadratic (row)
open MasonGuardRational (read)
open NamedRootIsolation2225 (InverseSeparation)
open NamedRootUniquenessInterface2225 (Isolated)
open WindowSlope (le)

theorem increasing (c l q z : Int) (Z : 0<z) (a b : Value) (k : Int) (K : 0<k)
    (L : a.d≤k*(l*a.d+2*q*a.v)) (R : b.d≤k*(l*b.d+2*q*b.v)) :
    InverseSeparation (row c l q z Z) a b := by
  intro h H
  refine ⟨h*k*z,Int.mul_pos (Int.mul_pos H K) Z,?_⟩
  intro x y X Y S
  exact Or.inl (QuadraticSlope2225.rational c l q z Z a b x y K H L R X.1 Y.2
    (Int.le_of_lt (RelationalTail.pos H S)) S)

theorem decreasing (c l q z : Int) (Z : 0<z) (a b : Value) (k : Int) (K : 0<k)
    (L : a.d≤k*((-l)*a.d+2*(-q)*a.v)) (R : b.d≤k*((-l)*b.d+2*(-q)*b.v)) :
    InverseSeparation (row c l q z Z) a b := by
  intro h H
  refine ⟨h*k*z,Int.mul_pos (Int.mul_pos H K) Z,?_⟩
  intro x y X Y S
  have E := QuadraticSlope2225.rational (-c) (-l) (-q) z Z a b x y K H L R X.1 Y.2
    (Int.le_of_lt (RelationalTail.pos H S)) S
  change RelationalTail.Sep (h*k*z) (read (RowSignReflection.reflected (row c l q z Z)) x)
    (read (RowSignReflection.reflected (row c l q z Z)) y) at E
  rw [RowSignReflection.read_eq,RowSignReflection.read_eq] at E
  exact Or.inr (OrientedCut.reflected.mp E)

open TwoIrrationalFixture2215 (p l r)
open MovingWindow (atom)
theorem twoIsolated : Isolated p (atom 0) l ∧ Isolated p r (atom 1) := by
  have A : InverseSeparation p (atom 0) l :=
    decreasing 1 (-8) 8 1 (by decide) (atom 0) l 1 (by decide) (by decide) (by decide)
  have B : InverseSeparation p r (atom 1) :=
    increasing 1 (-8) 8 1 (by decide) r (atom 1) 1 (by decide) (by decide) (by decide)
  exact ⟨NamedRootUniquenessInterface2225.isolatedOfRoot p _ _ TwoIrrationalFixture2215.disjointBrackets.1
      (NamedRootUniquenessInterface2225.uniqueOfSeparation p _ _ (by decide) A),
    NamedRootUniquenessInterface2225.isolatedOfRoot p _ _ TwoIrrationalFixture2215.disjointBrackets.2
      (NamedRootUniquenessInterface2225.uniqueOfSeparation p _ _ (by decide) B)⟩

#print axioms increasing
#print axioms decreasing
#print axioms twoIsolated
end CoefficientPole.QuadraticIsolatedRoots2225
