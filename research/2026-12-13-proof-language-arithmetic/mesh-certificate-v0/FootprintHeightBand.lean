import BoundedFootprint
import OrdinarySuperlevel
set_option autoImplicit false
namespace FootprintHeightBand
open ModulusZone (Value)
open RationalDensity (Graph)
open MovingWindow (atom)
open WindowSlope (le)

theorem exact {a b : Value} {G : Graph} {E : Value → Prop} {M : Int}
    (ab : CutAudit.lt a b) (hm : 0<M)
    (zero : ∀ x, G x (atom 0)) (hn : ∀ x v, G x v → 0≤v.v)
    (bounded : ∀ x v, G x v → v.v=0 ∨ (E x ∧ le v (atom M)))
    (H : Value) (positive : 0<H.v)
    (attained : ∀ x, E x → OrdinarySuperlevel.high G H x) :
    OrdinaryFreeSeam.Integrates G a b ↔ OrdinaryFootprint.Vanishes E a b := by
  constructor
  · intro g
    exact FootprintIdeal.subset attained
      (OrdinarySuperlevel.superlevel_vanishes ab zero (MixedCriterion.law g.2) H positive)
  · exact BoundedFootprint.integral ab hm zero hn bounded

#print axioms exact
end FootprintHeightBand
