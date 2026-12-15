import SpikeWaveTotal
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open WindowSlope (area)
open MovingWindow (atom)
open CircleCover (reflect)
open OrientedCut (neg involution)
open SignedOrderCore PairArithmetic

def signedTailReady (n : Nat) : Ready (ordinary wave origin (site (n+1))) :=
  slice whole (fun z=>CutHost.asymm z z) (anti (Nat.zero_le _)) (dyadic_positive _)

theorem normalized_tail_cap (n : Nat) :
    CutHost.Same (rat (area (atom 0) (val (n+1)) (val (n+1)))) (rat (stockValue 1 n)) := by
  apply stock_rat
  obtain ⟨v,d⟩ := tail_raw (n+1)
  change (area (atom 0) (val (n+1)) (val (n+1))).v * scale4 (n+1) =
    1*(area (atom 0) (val (n+1)) (val (n+1))).d
  rw [v,d]

theorem signed_tail_bounds (n : Nat) :
    (¬less (integral (signedTailReady n)) (rat (stockValue (-1) n))) ∧
    (¬less (rat (stockValue 1 n)) (integral (signedTailReady n))) := by
  let w := signedTailReady n
  have b := abs_tail_bound (n+1)
  have c : ¬less (rat (stockValue 1 n)) (integral (abs_ready w)) :=
    fun e => b ((replace_order (back (normalized_tail_cap n)) (identity _)).mp e)
  have d : ¬less (rat (stockValue 1 n)) (absolute (integral w)) := by
    intro h
    exact (CutHost.cotrans h (integral (abs_ready w))).elim c (triangle w)
  refine ⟨?_,?_⟩
  · rintro ⟨p,u,l⟩
    apply d
    refine ⟨neg p,?_,Or.inr ?_⟩
    · have h := Directed.reverse_order l
      change CutAudit.lt (neg (stockValue (-1) n)) (neg p) at h
      exact h
    change (integral w).U (neg (neg p))
    rw [involution]
    exact u
  · rintro ⟨p,u,l⟩
    exact d ⟨p,u,Or.inl l⟩

#print axioms normalized_tail_cap
#print axioms signed_tail_bounds
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
