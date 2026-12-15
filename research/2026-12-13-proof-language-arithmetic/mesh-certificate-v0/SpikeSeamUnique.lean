import SpikeSeamOptimum
import SpikeSeamStrict
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)

theorem skipped_edge {n m : Nat} (h : n+1<m) (r : Ready (ordinary wave (site m) (site n))) :
    less (absolute (integral r)) (absolute (integral (one_shell n))) := by
  have a := edge_norm (integral_sum (prefixReady n) (prefixReady m) r)
  have b := raise_left (seam_norm_strict h) (norm_anti (Nat.le_refl n))
  have c := (replace_order (plus_congr (prefix_norm m) (identity _)) (shell_norm_sum n)).mpr b
  exact (CutHost.cotrans c _).resolve_left a

theorem exact_or_skipped {n k : Nat} (d : SeamChain n k) :
    d = initialChain n k ∨ less (variation d.division (prefixReady n))
      (variation (alignedFrom n k) (prefixReady n)) := by
  induction d with
  | base n => exact .inl rfl
  | @step m n k h d ih =>
    by_cases e : n+1=m
    · subst m
      rcases ih with g|g
      · subst d
        exact .inl rfl
      exact .inr (raise_left g (B:=absolute (integral (one_shell n)))
        (D:=absolute (integral (one_shell n))) (fun z => CutHost.asymm z z))
    have z : n+1<m := Nat.lt_of_le_of_ne h e
    let r := last_part (prefixReady n) d.division (.leaf (site_strict h))
    exact .inr (strict_pair_right (chain_dominance shell_norm_sum d h) (skipped_edge z r))

theorem seam_unique {n k : Nat} (d : SeamChain n k) :
    (¬less (variation d.division (prefixReady n)) (variation (alignedFrom n k) (prefixReady n)))
    ↔ d = initialChain n k := by
  constructor
  · intro h
    exact (exact_or_skipped d).resolve_right h
  intro e
  rw [e,initial_division]
  exact fun z => CutHost.asymm z z

#print axioms skipped_edge
#print axioms exact_or_skipped
#print axioms seam_unique
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
