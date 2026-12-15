import SpikeSeamChain
import SpikeShellNormSum
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (rat less)
open SignedOrderCore PairArithmetic

def initialChain (n : Nat) : (k : Nat) → SeamChain n k
  | 0 => .base n
  | k+1 => .step (Nat.lt_succ_self n) (initialChain (n+1) k)

theorem initial_division (n k : Nat) :
    (initialChain n k).division = alignedFrom n k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [initialChain,SeamChain.division,ih]
    rfl

theorem seam_optimal {n k : Nat} (d : SeamChain n k) :
    ¬less (variation (alignedFrom n k) (prefixReady n))
      (variation d.division (prefixReady n)) :=
  chain_dominance shell_norm_sum d (Nat.le_refl n)

theorem seam_maximum (n k : Nat) :
    ∃ c : SeamChain n k, c.division = alignedFrom n k ∧
      ∀ d : SeamChain n k, ¬less (variation c.division (prefixReady n))
        (variation d.division (prefixReady n)) := by
  refine ⟨initialChain n k,initial_division n k,fun d => ?_⟩
  rw [initial_division]
  exact seam_optimal d

theorem exact_seam_price (n k : Nat) (d : SeamChain n k) :
    ¬less (integral (abs_ready (prefixReady n)))
      (plusPoint (variation d.division (prefixReady n)) (rat (alignedDeficit (n+k)))) := by
  have t := aligned_reduces n k _ (remainder_deficit (n+k))
  exact fun z => grow_sum (seam_optimal d) (fun e => CutHost.asymm e e)
    ((replace_order t (identity _)).mp z)

#print axioms initial_division
#print axioms seam_optimal
#print axioms seam_maximum
#print axioms exact_seam_price
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
