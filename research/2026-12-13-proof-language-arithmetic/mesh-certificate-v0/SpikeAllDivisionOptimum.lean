import SpikeFlattenCuts
import SpikeChainAll
import SpikeSeamStrict
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)

theorem arbitrary_division {T : Point} (n k : Nat) (d : Division origin T)
    (b : ¬less (site n) T) (w : Ready (ordinary wave origin T)) (m : cutCount d≤k) :
    ¬less (variation (alignedFrom n k) (prefixReady n)) (variation d w) :=
  fun z => arbitrary_chain k n (flatten d) b w m
    ((replace_order (identity _) (back (flatten_sound d w))).mp z)

theorem division_optimum (n k : Nat) (d : Division origin (site n)) (m : cutCount d≤k) :
    ¬less (variation (alignedFrom n k) (prefixReady n)) (variation d (prefixReady n)) :=
  arbitrary_division n k d (fun z=>CutHost.asymm z z) (prefixReady n) m

theorem division_price (n k : Nat) (d : Division origin (site n)) (m : cutCount d≤k) :
    ¬less (integral (abs_ready (prefixReady n))) (plusPoint
      (variation d (prefixReady n)) (rat (alignedDeficit (n+k)))) := by
  have e := aligned_reduces n k _ (remainder_deficit (n+k))
  exact fun z => grow_sum (division_optimum n k d m) (fun e=>CutHost.asymm e e)
    ((replace_order e (identity _)).mp z)

theorem aligned_cut_count (n k : Nat) : cutCount (alignedFrom n k) = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k h =>
    change cutCount (alignedFrom (n+1) k)+0+1=k+1
    rw [h]

theorem exact_global_tolerance (p : ModulusZone.Value) (k : Nat) :
    (∃ d : Division origin (site 0), cutCount d ≤ k ∧
      ¬less (plusPoint (variation d whole) (rat p)) (integral (abs_ready whole)))
    ↔ DepthWithin p k := by
  have e := aligned_exact_deficit k
  constructor
  · rintro ⟨d,m,h⟩ insuff
    have f := strict_pair_right (division_optimum 0 k d m) insuff
    exact h ((replace_order (identity _) (back e)).mp f)
  · intro h
    refine ⟨alignedFrom 0 k,?_,?_⟩
    · rw [aligned_cut_count]
      exact Nat.le_refl _
    · intro z
      exact grow_sum (fun w => CutHost.asymm w w) h ((replace_order (identity _) e).mp z)

#print axioms exact_global_tolerance
#print axioms arbitrary_division
#print axioms division_optimum
#print axioms division_price
#print axioms aligned_cut_count
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
