import SpikeAlignedDepth
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open SignedOrderCore PairArithmetic

def finiteWeight (v : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => finiteWeight v n + v n

theorem selected_floor (f : Nat → Nat) (h : ∀ i, f i < f (i+1)) :
    ∀ n, n ≤ f n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le _
  | succ n g =>
    exact Nat.le_trans (Nat.succ_le_succ g) (h n)

theorem sum_dominance {a b : Nat → Int} (h : ∀ i, a i ≤ b i) :
    ∀ n, finiteWeight a n ≤ finiteWeight b n := by
  intro n
  induction n with
  | zero => exact refl _
  | succ n ih => exact orderJoin ih (h n)

/-- With antitone weights and distinct increasingly indexed sites,
the initial block maximizes the total selected weight. -/
theorem optimal_initial_block (v : Nat → Int)
    (decreases : ∀ {i j}, i≤j → v j≤v i)
    (f : Nat → Nat) (ordered : ∀ i, f i < f (i+1)) (n : Nat) :
    finiteWeight (fun i=>v (f i)) n ≤ finiteWeight v n :=
  sum_dominance (fun i=>decreases (selected_floor f ordered i)) n

#print axioms selected_floor
#print axioms sum_dominance
#print axioms optimal_initial_block
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
