import SpikeLadderSaturation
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

def wholeShellReading (L : PeakLadder) := L.reading 2 ⊞ L.reading 1

theorem high_crossing (h : ¬less c.m (wholeShellReading L)) :
    (absolute (integral c.second) ⊞ wholeShellReading L) ≡ₚ c.m := by
  let A := wholeShellReading L
  let V := A ⊞ reflect c.m
  have n : ¬less origin V := fun e=>h
    (positive_gap.mp (CutHost.left.mp e))
  have s := via c.crossing_cost (via (split_negative n).2.2 (swap_gap A c.m))
  have z : ((c.m ⊞ reflect A) ⊞ A) ≡ₚ c.m :=
    via (commute _ A) (via (plus_congr (back (double_reverse A)) (identity _))
      (rev_add (commute _ _)))
  exact via (plus_congr s (identity _)) z

theorem capped_high (k : Nat) (h : ¬less c.m (wholeShellReading L)) :
    (c.K k ⊞ L.bonus (k+2)) ≡ₚ
    (c.S k ⊞ (wholeShellReading L ⊞ wholeShellReading L)) := by
  let A := wholeShellReading L
  let B := absolute (integral c.second)
  have p := L.price_step 1 k
  rw [Nat.add_comm 1 k] at p
  exact via (swap (L.score 1 k) c.m (L.bonus (k+2)))
    (via (plus_congr (via (commute _ _) (back p)) (back (c.high_crossing h)))
      (via (plus_congr (plus_congr (identity _) (L.shell_norm_sum 1)) (identity _))
        (via (plus_assoc (L.score 2 k) A (B ⊞ A))
          (via (plus_congr (identity _) (via (back (plus_assoc A B A))
            (via (plus_congr (commute _ _) (identity _)) (plus_assoc B A A))))
            (back (plus_assoc (L.score 2 k) B (A ⊞ A)))))))

#print axioms high_crossing
#print axioms capped_high
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
