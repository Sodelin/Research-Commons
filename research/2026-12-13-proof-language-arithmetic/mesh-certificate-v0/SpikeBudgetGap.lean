import SpikePeakGain
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point less)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same
namespace PeakLadder
variable (L : PeakLadder)

theorem score_strict (n : Nat) {j k : Nat} (h : j < k) :
    less (L.score n j) (L.score n k) := by
  induction h with
  | refl => exact L.aligned_more n j
  | step _ ih => exact CutHost.trans ih (L.aligned_more n _)

/-- Every under-budget partition is strictly beaten by the full-budget optimum. -/
theorem unused_budget_strict (n k : Nat) (d : Division origin (L.site n))
    (h : cutCount d < k) :
    less (variation d (L.prefixReady n)) (L.score n k) :=
  ((CutHost.cotrans (L.score_strict n h) (variation d (L.prefixReady n))).resolve_left
    (L.division_optimum n (cutCount d) d (Nat.le_refl _)))

theorem aligned_count (n j : Nat) : cutCount (L.alignedFrom n j) = j := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => exact congrArg Nat.succ (ih (n+1))

/-- Of all partitions with at most the shorter budget, the aligned partition
    at that shorter budget realizes the minimum loss from the tighter budget. -/
theorem budget_gap_sharp (n j k : Nat) (h : j < k) :
    (∀ d : Division origin (L.site n), cutCount d ≤ j →
      ¬less (L.score n j) (variation d (L.prefixReady n)) ∧
        less (variation d (L.prefixReady n)) (L.score n k)) ∧
    (∃ d : Division origin (L.site n), cutCount d = j ∧
      CutHost.Same (variation d (L.prefixReady n)) (L.score n j)) := by
  constructor
  · intro d m
    exact ⟨L.division_optimum n j d m, L.unused_budget_strict n k d (Nat.lt_of_le_of_lt m h)⟩
  · exact ⟨L.alignedFrom n j, L.aligned_count n j, identity _⟩

/-- Extra capacity is valued by the realized seam credits, independently of
    how the partition tree groups its leaves. -/
def budgetCredit (n j : Nat) : Nat → Point
  | 0 => origin
  | steps+1 => L.bonus (n+(j+steps)+1) ⊞ budgetCredit n j steps

theorem price_span (n j steps : Nat) :
    L.score n (j+steps) ≡ₚ (L.budgetCredit n j steps ⊞ L.score n j) := by
  induction steps with
  | zero => exact back (zero_plus _)
  | succ steps ih =>
    exact via (L.price_step n (j+steps))
      (via (plus_congr (identity _) ih) (back (plus_assoc _ _ _)))

#print axioms score_strict
#print axioms unused_budget_strict
#print axioms aligned_count
#print axioms budget_gap_sharp
#print axioms price_span
end PeakLadder
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
