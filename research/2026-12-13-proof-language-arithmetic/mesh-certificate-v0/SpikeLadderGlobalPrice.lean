import SpikeLadderSaturationPrice
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)



open SignedOrderCore PairArithmetic




private theorem swap (A B C : Point) : ((A ⊞ B) ⊞ C) ≡ₚ ((A ⊞ C) ⊞ B) :=
  via (plus_assoc _ _ _) (via (plus_congr (identity _) (commute _ _)) (back (plus_assoc _ _ _)))

private theorem reflect_lt {X Y : Point} : less X Y → less (reflect Y) (reflect X) := by
  rintro ⟨p,a,b⟩
  refine ⟨OrientedCut.neg p, ?_, ?_⟩
  · change Y.L (OrientedCut.neg (OrientedCut.neg p))
    rw [OrientedCut.involution]
    exact b
  change X.U (OrientedCut.neg (OrientedCut.neg p))
  rw [OrientedCut.involution]
  exact a

theorem low_crossing (h : ¬less (wholeShellReading L) c.m) :
    (absolute (integral c.second) ⊞ c.m) ≡ₚ wholeShellReading L := by
  let A := wholeShellReading L
  let V := A ⊞ reflect c.m
  have n : ¬less V origin := by
    intro e
    have t := (replace_order (via (reflect_rational (MovingWindow.atom 0)) (stock_rat rfl))
      (swap_gap A c.m)).mp (reflect_lt e)
    exact h (positive_gap.mp (CutHost.left.mp t))
  have s := via c.crossing_cost (split_positive n).2.2
  have z : ((A ⊞ reflect c.m) ⊞ c.m) ≡ₚ A :=
    via (commute _ _) (via (plus_congr (back (double_reverse _)) (identity _))
      (rev_add (commute _ _)))
  exact via (plus_congr s (identity _)) z

theorem capped_low (k : Nat) (h : ¬less (wholeShellReading L) c.m) :
    (c.K k ⊞ L.bonus (k+2)) ≡ₚ (c.S k ⊞ (c.m ⊞ c.m)) := by
  let A := wholeShellReading L
  let B := absolute (integral c.second)
  have p := L.price_step 1 k
  rw [Nat.add_comm 1 k] at p
  exact via (swap (L.score 1 k) c.m (L.bonus (k+2)))
    (via (plus_congr (via (commute _ _) (back p)) (identity _))
      (via (plus_congr (plus_congr (identity _) (L.shell_norm_sum 1)) (identity _))
        (via (plus_congr (plus_congr (identity _) (back (c.low_crossing h))) (identity _))
          (via (plus_congr (back (plus_assoc (L.score 2 k) B c.m)) (identity _))
            (plus_assoc (L.score 2 k ⊞ B) c.m c.m)))))

def effective (c : Segment L) : Point := inf c.m (wholeShellReading L)
def twice (A : Point) : Point := A ⊞ A

theorem two_score_balance (k : Nat) :
    (c.K k ⊞ L.bonus (k+2)) ≡ₚ (c.S k ⊞ twice c.effective) := by
  apply CutHost.tight <;> intro z
  · refine order_cases c.m (wholeShellReading L) ?_ ?_
    · intro h
      have t := via (c.capped_high k h) (plus_congr (identity _)
        (plus_congr (back (lesser h)) (back (lesser h))))
      exact CutHost.asymm z ((replace_order t (back t)).mp z)
    intro h
    have t := via (c.capped_low k h) (plus_congr (identity _)
      (plus_congr (back (Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.least h)) (back (Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.least h))))
    exact CutHost.asymm z ((replace_order t (back t)).mp z)
  refine order_cases c.m (wholeShellReading L) ?_ ?_
  · intro h
    have t := via (c.capped_high k h) (plus_congr (identity _)
      (plus_congr (back (lesser h)) (back (lesser h))))
    exact CutHost.asymm z ((replace_order (back t) t).mp z)
  intro h
  have t := via (c.capped_low k h) (plus_congr (identity _)
    (plus_congr (back (Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.least h)) (back (Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.least h))))
  exact CutHost.asymm z ((replace_order (back t) t).mp z)

theorem signed_advantage (k : Nat) :
    (reflect (c.S k) ⊞ c.K k) ≡ₚ
      (reflect (L.bonus (k+2)) ⊞ twice c.effective) := by
  have h := rev_add (c.two_score_balance k)
  exact back (rev_add (via (back h) (via (back (plus_assoc _ _ _)) (commute _ _))))

#print axioms low_crossing
#print axioms capped_low
#print axioms two_score_balance
#print axioms signed_advantage
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
