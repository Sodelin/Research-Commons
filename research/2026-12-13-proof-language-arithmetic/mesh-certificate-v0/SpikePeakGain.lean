import SpikePeakLadder
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

def waveLadder : PeakLadder where
  wave := wave
  site := site
  pos := dyadic_positive
  down := dyadic_decrease
  cofinal := dyadic_cofinal
  prefixReady := prefixReady
  one_shell := one_shell
  reading := fun n => rat (geometricNorm n)
  prefix_norm := prefix_norm
  smaller := fun n => seam_norm_strict (Nat.lt_succ_self n)
  shell_norm_sum := shell_norm_sum
  polarity := even
  full_shell_sign := fun n _ _ w l r => full_shell_sign n w l r

namespace PeakLadder
variable (L : PeakLadder)

def score (n k : Nat) := variation (L.alignedFrom n k) (L.prefixReady n)
def bonus (n : Nat) := L.reading n ⊞ L.reading n

theorem price_step (n k : Nat) : L.score n (k+1) ≡ₚ
    (L.bonus (n+k+1) ⊞ L.score n k) := by
  induction k generalizing n with
  | zero =>
    exact via (plus_congr (L.prefix_norm (n+1)) (L.shell_norm_sum n))
      (via (back (plus_assoc _ _ _)) (plus_congr (identity _) (back (L.prefix_norm n))))
  | succ k ih =>
    have h := ih (n+1)
    rw [Nat.add_right_comm n 1 k] at h
    exact via (plus_congr h (identity (absolute (integral (L.one_shell n)))))
      (plus_assoc _ _ _)

theorem marginal_decrease (n : Nat) : less (L.bonus (n+1)) (L.bonus n) :=
  raise_left (L.smaller n) (CutHost.asymm (L.smaller n))

theorem best_increment (n k : Nat) (d : Division origin (L.site n)) (m : cutCount d ≤ k+1) :
    ¬less (L.bonus (n+k+1) ⊞ L.score n k) (variation d (L.prefixReady n)) :=
  fun h => L.division_optimum n (k+1) d m ((replace_order (back (L.price_step n k)) (identity _)).mp h)

#print axioms price_step
#print axioms marginal_decrease
#print axioms best_increment
end PeakLadder
#print axioms waveLadder
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
