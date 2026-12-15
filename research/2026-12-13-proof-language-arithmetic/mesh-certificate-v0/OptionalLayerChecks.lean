import OptionalTailBudget
set_option autoImplicit false
namespace OptionalLayerChecks
open ModulusZone (Value)
open RationalDensity (Graph)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open OrdinaryCutReplacement (SameTests)
open RelationalTail (Cauchy Sep)
open OptionalLayers (Layer)
open DirectedOptionalLayers (stage union)
open VisibleConservative (visible)
open OptionalTailBudget (LocalCap)
open MovingWindow (atom)
open EndpointMotion (add)
open WindowSlope (le)

theorem fixed_visible (G : Graph) (ds : Nat → Layer) (D : Graph)
    (a b : Value) (n : Nat) :
    Cauchy (ordinary (visible (stage G ds n) D) a b) ↔
      Cauchy (ordinary (visible G D) a b) := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    exact (OptionalLayers.visible_cauchy (ds n).zero).trans ih

theorem all_prefixes {G : Graph} {a b : Value} (g : Integrates G a b) (ds : Nat → Layer) :
    (∀ n, Integrates (stage G ds n) a b) ↔
    (∀ n, Cauchy (ordinary (visible G (ds n).defect) a b)) := by
  constructor
  · intro h n
    exact (fixed_visible G ds (ds n).defect a b n).mp
      ((VisibleConservative.exact (ds n).zero (h n)).mp (h (n+1)))
  · intro layer n
    induction n with
    | zero => exact g
    | succ n ih =>
      exact (VisibleConservative.exact (ds n).zero ih).mpr
        ((fixed_visible G ds (ds n).defect a b n).mpr (layer n))

theorem sufficient_by_layer {G : Graph} {a b : Value} (g : Integrates G a b)
    (ds : Nat → Layer) (w r : Nat → Value) (h : LocalCap G ds w a b)
    (res : ∀ i, le (add (w i) (r (i+1))) (r i))
    (nonneg : ∀ i, le (atom 0) (r i))
    (small : ∀ j : Int, 0<j → ∃ n, ¬Sep j (atom 0) (r n))
    (layers : ∀ n, Cauchy (ordinary (visible G (ds n).defect) a b)) :
    Integrates (union G ds) a b ∧ SameTests G (union G ds) a b :=
  OptionalTailBudget.sufficient_by_reserve w r ds g h res nonneg small
    ((all_prefixes g ds).mpr layers)

#print axioms fixed_visible
#print axioms all_prefixes
#print axioms sufficient_by_layer
end OptionalLayerChecks
