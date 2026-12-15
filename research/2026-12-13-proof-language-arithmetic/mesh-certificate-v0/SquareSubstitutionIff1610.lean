import IntegralOrdinateBound1610
import SquareBoundedSubstitution
set_option autoImplicit false
namespace SquareSubstitutionIff
open ModulusZone (Value)
open RationalDensity (Graph)
open RationalSquareObstruction (squarePulled)
open SquarePreimageAdmission (PreimageDense Admits density_iff)
open MovingWindow (atom)
open WindowSlope (le)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open NamedGraph (Agree)
variable {G : Graph}

/-- For an integrable target on [1,4], legal source preimages are
    the exact requirement for ordinary square substitution on [1,2].
    The ordinary target integral supplies a finite amplitude bound. -/
theorem exact (g : Integrates G (atom 1) (atom 4)) :
    PreimageDense G (atom 1) (atom 2) ↔
      Integrates (squarePulled G) (atom 1) (atom 2) ∧
      Agree (ordinary (squarePulled G) (atom 1) (atom 2)) (ordinary G (atom 1) (atom 4)) := by
  constructor
  · intro d
    obtain ⟨B,hB,h⟩ := IntegralOrdinateBound.bounded g
    exact SquareBoundedSubstitution.ordinary_substitution hB (fun x v p q e=>h x v p q e) (density_iff.mpr d) g
  · intro h
    exact density_iff.mp (OrdinaryTag.supply.mp h.1.1).2

theorem admitted_squares (g : Integrates G (atom 1) (atom 4))
    (h : ∀ t,le (atom 1) t → le t (atom 2) → Admits G (SquareTaggedTransport.sq t)) :
    Integrates (squarePulled G) (atom 1) (atom 2) ∧
      Agree (ordinary (squarePulled G) (atom 1) (atom 2)) (ordinary G (atom 1) (atom 4)) :=
  (exact g).mp (density_iff.mp (SquarePreimageAdmission.all_preimages h))

#print axioms exact
#print axioms admitted_squares
end SquareSubstitutionIff
