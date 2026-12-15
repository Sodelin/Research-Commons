import SpikeOuterCap
import SpikePrimitiveCap
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
variable {T : Point}

theorem arbitrary_chain (k n : Nat) {j : Nat} (d : CutChain origin T j)
    (b : ¬less (site n) T) (w : Ready (ordinary wave origin T)) (m : j≤k) :
    ¬less (variation (alignedFrom n k) (prefixReady n)) (variation d.tree w) := by
  induction k generalizing n T j with
  | zero =>
    cases d with
    | leaf a => exact fun z => primitive_prefix n a b ((replace_order (prefix_norm n) (identity _)).mp z)
    | push d q => exact False.elim (Nat.not_succ_le_zero _ m)
  | succ k ih =>
    let P := variation (alignedFrom n (k+1)) (prefixReady n)
    cases d with
    | leaf a =>
      have t := variation_lower (alignedFrom n (k+1)) (prefixReady n)
      have u : ¬less (absolute (integral (prefixReady n))) (absolute (integral w)) :=
        fun z => primitive_prefix n a b ((replace_order (prefix_norm n) (identity _)).mp z)
      exact fun z => (CutHost.cotrans z _).elim t u
    | @push _ M j d q =>
      have bound : ∀ {Y : Point} {i : Nat}, (e : CutChain origin Y i) → (x : less Y T) → i≤k →
          ¬less (site (n+1)) Y → ¬less P (variation (.join e.tree (.leaf x)) w) := by
        intro Y i e x ik l
        let u := first_part w e.tree (.leaf x)
        let v := last_part w e.tree (.leaf x)
        have s := grow_sum (primitive_prefix (n+1) e.tree.ordered l)
          (primitive_prefix n (CutHost.trans e.tree.ordered x) b)
        have t := edge_norm (integral_sum w u v)
        have g : ¬less (absolute (integral (one_shell n))) (absolute (integral v)) :=
          fun z => (CutHost.cotrans ((replace_order (shell_norm_sum n) (identity _)).mp z) _).elim s t
        exact grow_sum (ih (n+1) e l u ik) g
      intro win
      apply bound d q (Nat.le_of_succ_le_succ m) _ win
      intro bad
      have h := CutHost.trans bad q
      have s := slice (one_shell n) (fun z => CutHost.asymm z z) b h
      have t := pure_sub (one_shell n) s (fun z => CutHost.asymm z z) b (shell_pure n)
      exact cap_outer w (dyadic_positive _) h s t k bound d q (Nat.le_of_succ_le_succ m) win

theorem all_chain_optimum (n k : Nat) (d : CutChain origin (site n) k) :
    ¬less (variation (alignedFrom n k) (prefixReady n)) (variation d.tree (prefixReady n)) :=
  arbitrary_chain k n d (fun z => CutHost.asymm z z) _ (Nat.le_refl k)

#print axioms arbitrary_chain
#print axioms all_chain_optimum
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
