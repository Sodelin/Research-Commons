import SpikeUniquePositions
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
variable {T : Point}

theorem positions_suffice (n : Nat) {k : Nat} (d : CutChain origin T k)
    (b : CutHost.Same T (site n)) (w : Ready (ordinary wave origin T))
    (p : Positioned n d) :
    CutHost.Same (variation d.tree w) (variation (alignedFrom n k) (prefixReady n)) := by
  induction d generalizing n with
  | leaf a => exact window_same w (prefixReady n) (identity _) b
  | @push T M k e q ih =>
    let u := first_part w e.tree (.leaf q)
    let v := last_part w e.tree (.leaf q)
    exact plus_congr (ih (n+1) p.1 u p.2) (window_same v (one_shell n) p.1 b)

theorem position_criterion (cap : StrictCap) (n : Nat) (d : Division origin (site n)) :
    CutHost.Same (variation d (prefixReady n))
      (variation (alignedFrom n (cutCount d)) (prefixReady n)) ↔ Positioned n (flatten d) := by
  constructor
  · intro e
    apply division_forced cap n d
    intro h
    have z := (replace_order e (identity _)).mp h
    exact CutHost.asymm z z
  intro p
  exact via (back (flatten_sound d (prefixReady n)))
    (positions_suffice n (flatten d) (identity _) _ p)

#print axioms positions_suffice
#print axioms position_criterion
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
