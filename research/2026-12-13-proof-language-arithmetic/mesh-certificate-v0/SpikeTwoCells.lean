import SpikeSnapEnds
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
open SignedOrderCore (positive)
local infix:50 " ≡ₚ " => CutHost.Same
variable {F : Data} {A B M R : Point}

theorem window_same (u : Ready (ordinary F A B)) (v : Ready (ordinary F M R))
    (a : A ≡ₚ M) (b : B ≡ₚ R) : absolute (integral u) ≡ₚ absolute (integral v) :=
  congruent (positive 0) absolute_lip (CutHost.tight (move_window u v a b)
    (move_window v u (back a) (back b)))

theorem cut_same (w : Ready (ordinary F A B)) (p : less A M) (q : less M B)
    (x : less A R) (y : less R B) (e : M ≡ₚ R) :
    variation (cutAt p q) w ≡ₚ variation (cutAt x y) w :=
  plus_congr
    (window_same (first_part w (.leaf p) (.leaf q)) (first_part w (.leaf x) (.leaf y))
      (identity _) e)
    (window_same (last_part w (.leaf p) (.leaf q)) (last_part w (.leaf x) (.leaf y))
      e (identity _))

theorem shell_pure (n : Nat) : ¬ Mixed (one_shell n) :=
  (attained (.leaf (dyadic_decrease n)) (one_shell n)).mp (shell_attains n)

/-- Any common upper bound for all seam splits bounds every represented split.
    A hypothetical strict improvement suffices; no real comparison oracle. -/
theorem seams_control (n : Nat) (P : Point)
    (g : ∀ i, ∀ b : less (site i) (site n),
      ¬less P (variation (cutAt (dyadic_positive i) b) (prefixReady n)))
    (a : less origin M) (b : less M (site n)) :
    ¬less P (variation (cutAt a b) (prefixReady n)) := by
  intro win
  obtain ⟨j,t⟩ := dyadic_cofinal M a
  induction j with
  | zero => exact anti (Nat.zero_le n) (CutHost.trans t b)
  | succ j ih =>
    have left := (CutHost.cotrans win
      (variation (cutAt (dyadic_positive (j+1)) (CutHost.trans t b)) (prefixReady n))).resolve_left
      (g _ _)
    have step (r : less M (site j)) : False := by
      have ord : n ≤ j := Nat.le_of_not_lt (fun h => anti h (CutHost.trans t b))
      by_cases eq : n = j
      · subst j
        exact peak_right_end (prefixReady n) (one_shell n) (dyadic_positive _) t b left
          (shell_pure _)
      have d := site_strict (Nat.lt_of_le_of_ne ord eq)
      have right := (CutHost.cotrans win
        (variation (cutAt (dyadic_positive j) d) (prefixReady n))).resolve_left (g _ _)
      exact peak_mixed (prefixReady n) (one_shell j) (dyadic_positive _) t r d left right
        (shell_pure _)
    have same := CutHost.tight step ih
    have d := (replace_order same (identity _)).mp b
    exact g j d ((replace_order (identity _) (cut_same (prefixReady n) a b
      (dyadic_positive _) d same)).mp win)

theorem two_cell_optimal (n : Nat) (a : less origin M) (b : less M (site n)) :
    ¬less (variation (alignedFrom n 1) (prefixReady n))
      (variation (cutAt a b) (prefixReady n)) := by
  refine seams_control n _ ?_ a b
  intro i r
  have h : n<i := Nat.lt_of_not_ge (fun z => anti z r)
  exact seam_optimal (.step h (.base i))

theorem two_cell_price (n : Nat) (a : less origin M) (b : less M (site n)) :
    ¬less (integral (abs_ready (prefixReady n)))
      (plusPoint (variation (cutAt a b) (prefixReady n)) (rat (alignedDeficit (n+1)))) := by
  have t := aligned_reduces n 1 _ (remainder_deficit (n+1))
  exact fun z => grow_sum (two_cell_optimal n a b) (fun e => CutHost.asymm e e)
    ((replace_order t (identity _)).mp z)

#print axioms window_same
#print axioms cut_same
#print axioms shell_pure
#print axioms seams_control
#print axioms two_cell_optimal
#print axioms two_cell_price
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
