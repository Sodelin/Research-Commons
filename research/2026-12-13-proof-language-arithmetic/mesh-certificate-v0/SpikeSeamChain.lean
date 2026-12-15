import SpikeAlignedDepth
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open CircleCover (reflect)
open SignedOrderCore PairArithmetic
local infix:50 " ≡ₚ " => CutHost.Same
local infixl:65 " ⊞ " => plusPoint

theorem edge_norm {A B C : Point} (e : B ≡ₚ (A ⊞ C)) :
    ¬less (absolute A ⊞ absolute B) (absolute C) := by
  have u : C ≡ₚ (reflect A ⊞ B) := back (rev_add e)
  have v : reflect C ≡ₚ (A ⊞ reflect B) :=
    via (reflected (via u (commute _ _))) (swap_gap B A)
  have g (X : Point) : ¬less (absolute X) (reflect X) := by
    rintro ⟨p,z,t⟩
    exact (reflect X).core.apart p t z.2
  rintro ⟨p,z,t|t⟩
  · exact grow_sum (g A) (above B (reflect B)) ⟨p,z,(u _).1.mp t⟩
  exact grow_sum (above A (reflect A)) (g B) ⟨p,z,(v _).1.mp t⟩

theorem prefix_norm (n : Nat) :
    absolute (integral (prefixReady n)) ≡ₚ rat (geometricNorm n) := by
  cases n with
  | zero => exact variation_coarse
  | succ n => exact norm_remainder n

theorem norm_anti {i n : Nat} (h : i≤n) :
    ¬less (rat (geometricNorm i)) (absolute (integral (prefixReady n))) := by
  intro e
  have t := CutHost.embed.mp ((replace_order (identity _) (prefix_norm n)).mp e)
  change 1*(5*scale4 n) < 1*(5*scale4 i) at t
  rw [Int.one_mul, Int.one_mul] at t
  exact noLt (scale (positive 4) (scale_monotone h)) t

theorem edge_bound {i n m : Nat} (a : i≤n) (b : n<m)
    (r : Ready (ordinary wave (site m) (site n))) :
    ¬less (rat (geometricNorm (i+1)) ⊞ rat (geometricNorm i)) (absolute (integral r)) := by
  have e := edge_norm (integral_sum (prefixReady n) (prefixReady m) r)
  have g := grow_sum (norm_anti (Nat.le_trans (Nat.succ_le_succ a) b)) (norm_anti a)
  exact fun z => (CutHost.cotrans z _).elim g e

/-- k internal seams, arbitrary strictly increasing indices when read outside in. -/
inductive SeamChain : Nat → Nat → Type where
  | base (n : Nat) : SeamChain n 0
  | step {m n k : Nat} (h : n < m) (d : SeamChain m k) : SeamChain n (k+1)

theorem site_strict {n m : Nat} (h : n<m) : less (site m) (site n) :=
  (CutHost.cotrans (dyadic_decrease n) (site m)).resolve_left (anti h)

def SeamChain.division {n k : Nat} : SeamChain n k → Division origin (site n)
  | .base n => .leaf (dyadic_positive n)
  | .step h d => .join d.division (.leaf (site_strict h))

theorem chain_dominance
    (tight : ∀ i, absolute (integral (one_shell i)) ≡ₚ
      (rat (geometricNorm (i+1)) ⊞ rat (geometricNorm i)))
    {n k : Nat} (d : SeamChain n k) {i : Nat} (a : i≤n) :
    ¬less (variation (alignedFrom i k) (prefixReady i))
      (variation d.division (prefixReady n)) := by
  induction d generalizing i with
  | base n =>
    exact fun z => norm_anti a ((replace_order (prefix_norm i) (identity _)).mp z)
  | @step m n k h d ih =>
    let r := last_part (prefixReady n) d.division (.leaf (site_strict h))
    have u := ih (Nat.le_trans (Nat.succ_le_succ a) h)
    have v : ¬less (absolute (integral (one_shell i))) (absolute (integral r)) :=
      fun z => edge_bound a h r ((replace_order (tight i) (identity _)).mp z)
    exact grow_sum u v

#print axioms edge_norm
#print axioms prefix_norm
#print axioms norm_anti
#print axioms edge_bound
#print axioms site_strict
#print axioms SeamChain.division
#print axioms chain_dominance
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
