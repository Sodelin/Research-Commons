import SpikeParts
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
open CutHost (Point less)
open RateGate (Ready)

local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

theorem strict_right (A : Point) {B C : Point} (h : less B C) :
    less (A ⊞ B) (A ⊞ C) :=
  (replace_order (commute A B) (commute A C)).mpr
    (raise_left h (fun e : less A A => CutHost.asymm e e))

theorem unique_parts {I D P N U V : Point}
    (p : P ≡ₚ (I ⊞ N)) (u : U ≡ₚ (I ⊞ V))
    (b : D ≡ₚ (P ⊞ N)) (c : D ≡ₚ (U ⊞ V)) :
    (P ≡ₚ U) ∧ (N ≡ₚ V) := by
  have h : N ≡ₚ V := by
    apply CutHost.tight
    · intro j
      have l := (replace_order p u).mpr (strict_right I j)
      have s := raise_left l (CutHost.asymm j)
      have e := (replace_order (back b) (back c)).mp s
      exact CutHost.asymm e e
    · intro j
      have l := (replace_order u p).mpr (strict_right I j)
      have s := raise_left l (CutHost.asymm j)
      have e := (replace_order (back c) (back b)).mp s
      exact CutHost.asymm e e
  exact ⟨via p (via (plus_congr (identity _) h) (back u)),h⟩

theorem integral_parts_unique {F : Data} {X Y U V : Point} (w : Ready (ordinary F X Y))
    (u : U ≡ₚ (integral w ⊞ V)) (c : integral (abs_ready w) ≡ₚ (U ⊞ V)) :
    (integral (pos_ready w) ≡ₚ U) ∧ (integral (neg_ready w) ≡ₚ V) :=
  unique_parts (split_net w) u (split_abs w) c

#print axioms strict_right
#print axioms unique_parts
#print axioms integral_parts_unique
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice
