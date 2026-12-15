import SpikeSignedCrop
import SpikeBudgetGap
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave.Crop
open CutHost (Point rat less)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same
variable (c : Crop)

private theorem peel (n k : Nat) :
    variation (alignedFrom n (k+1)) (prefixReady n) ≡ₚ
      (waveLadder.bonus (n+k+1) ⊞ variation (alignedFrom n k) (prefixReady n)) := by
  induction k generalizing n with
  | zero =>
    exact via (plus_congr (prefix_norm (n+1)) (shell_norm_sum n))
      (via (back (plus_assoc _ _ _)) (plus_congr (identity _) (back (prefix_norm n))))
  | succ k ih =>
    have h := ih (n+1)
    rw [Nat.add_right_comm n 1 k] at h
    exact via (plus_congr h (identity (absolute (integral (one_shell n))))) (plus_assoc _ _ _)

theorem crop_gain (k : Nat) : c.price (k+1) ≡ₚ (waveLadder.bonus (k+1) ⊞ c.price k) := by
  cases k with
  | zero =>
    exact via (plus_congr (prefix_norm 1) c.sharp_edge) (back (plus_assoc _ _ _))
  | succ k =>
    have g := peel 1 k
    rw [Nat.add_comm 1 k] at g
    exact via (plus_congr g (identity (absolute (integral c.lastShell)))) (plus_assoc _ _ _)

def credits (k : Nat) := waveLadder.budgetCredit 0 0 k

theorem crop_span (k : Nat) : c.price k ≡ₚ (credits k ⊞ c.price 0) := by
  induction k with
  | zero => exact back (zero_plus _)
  | succ k ih =>
    have h : credits (k+1) ≡ₚ (waveLadder.bonus (k+1) ⊞ credits k) := by
      change (waveLadder.bonus (0+(0+k)+1) ⊞ credits k) ≡ₚ _
      rw [Nat.zero_add,Nat.zero_add]
      exact identity _
    exact via (c.crop_gain k) (via (plus_congr (identity _) ih)
      (via (back (plus_assoc _ _ _)) (plus_congr (back h) (identity _))))

def twice (X : Point) := X ⊞ X

private theorem swap_pair (X Y Z : Point) : (X ⊞ (Y ⊞ Z)) ≡ₚ (Y ⊞ (X ⊞ Z)) :=
  via (back (plus_assoc _ _ _)) (via (plus_congr (commute _ _) (identity _)) (plus_assoc _ _ _))

theorem twice_split (X Y : Point) : twice (X ⊞ Y) ≡ₚ (twice X ⊞ twice Y) :=
  via (plus_assoc X Y (X ⊞ Y))
    (via (plus_congr (identity _) (swap_pair Y X Y)) (back (plus_assoc _ _ _)))

theorem baseline : (twice (c.price 0) ⊞ rat crossover) ≡ₚ c.tipPoint := by
  have g := via c.sharp_edge (commute _ _)
  exact via (plus_congr (identity _) (back at_cross))
    (via (back (plus_assoc _ _ _))
      (via (plus_congr (back (twice_split _ _)) (identity _))
        (via (plus_congr (plus_congr (back g) (back g)) (identity _)) (tip_all c.inside c.bound))))

/-- At every budget, the entire endpoint dependence is the same affine term. -/
theorem affine_price (k : Nat) :
    (twice (c.price k) ⊞ rat crossover) ≡ₚ (twice (credits k) ⊞ c.tipPoint) :=
  via (plus_congr (via (plus_congr (c.crop_span k) (c.crop_span k)) (twice_split _ _)) (identity _))
    (via (plus_assoc _ _ _) (plus_congr (identity _) c.baseline))

#print axioms crop_gain
#print axioms crop_span
#print axioms baseline
#print axioms affine_price
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.ClippedWave.Crop
