import SpikePeakSkipped
import SpikeBudgetGap
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point less)
open RateGate (Ready)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same
variable (L : PeakLadder) {T M : Point}

theorem shifted_bonus {i j : Nat} (h : i < j) : less (L.bonus j) (L.bonus i) := by
  induction h with
  | refl => exact L.marginal_decrease _
  | step _ ih => exact CutHost.trans (L.marginal_decrease _) ih

theorem shifted_credit (n k r : Nat) :
    less (L.budgetCredit n (k+1) (r+1)) (L.budgetCredit n 0 (r+1)) := by
  induction r with
  | zero =>
    exact raise_left (L.shifted_bonus (Nat.succ_lt_succ
      (Nat.add_lt_add_left (Nat.zero_lt_succ k) n))) (fun e=>CutHost.asymm e e)
  | succ r ih =>
    exact raise_left (L.shifted_bonus (Nat.succ_lt_succ
      (Nat.add_lt_add_left (Nat.add_lt_add_right (Nat.zero_lt_succ k) (r+1)) n))) (CutHost.asymm ih)

theorem credit_loss (n k r : Nat) (d : Division origin M) (m : cutCount d ≤ k)
    (q : less M T) (l : ¬less (L.site (n+r+1)) M) (b : ¬less (L.site n) T)
    (w : Ready (ordinary L.wave origin T)) :
    ¬less (L.score n (k+1) ⊞ L.budgetCredit n (k+1) r)
      (variation (.join d (.leaf q)) w ⊞ L.budgetCredit n 0 r) := by
  have p := L.price_span n (k+1) r
  rw [Nat.add_right_comm k 1 r] at p
  have t := L.price_span n 0 r
  rw [Nat.zero_add] at t
  have x := plus_congr (via p (commute _ _)) (identity (L.reading n))
  have y := via (plus_congr (identity (variation (.join d (.leaf q)) w))
    (via t (plus_congr (identity _) (L.prefix_norm n)))) (back (plus_assoc _ _ _))
  intro z
  exact L.skipped_loss n k r d m q l b w
    ((replace_order (back x) (back y)).mp
      (raise_left (B:=L.reading n) (D:=L.reading n) z (fun e=>CutHost.asymm e e)))

theorem skipped_strict (n k r : Nat) (d : Division origin M) (m : cutCount d ≤ k)
    (q : less M T) (l : ¬less (L.site (n+(r+1)+1)) M) (b : ¬less (L.site n) T)
    (w : Ready (ordinary L.wave origin T)) :
    less (variation (.join d (.leaf q)) w) (L.score n (k+1)) := by
  have z := strict_pair_right (A:=variation (.join d (.leaf q)) w)
    (C:=variation (.join d (.leaf q)) w) (fun e=>CutHost.asymm e e) (L.shifted_credit n k r)
  exact cancel_strict_right ((CutHost.cotrans z _).resolve_right (L.credit_loss n k (r+1) d m q l b w))

#print axioms shifted_bonus
#print axioms shifted_credit
#print axioms credit_loss
#print axioms skipped_strict
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
