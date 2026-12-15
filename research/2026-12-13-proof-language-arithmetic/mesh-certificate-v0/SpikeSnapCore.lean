import SpikeAlignedShells
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open CircleCover (reflect)
local infix:50 " ≡ₚ " => CutHost.Same
local infixl:65 " ⊞ " => plusPoint

variable {A B C D X : Point}

def score2 (P Q : Point) := absolute P ⊞ absolute Q

theorem score_swap (P Q : Point) : score2 P Q ≡ₚ score2 Q P := commute _ _

theorem abs_major (h : ¬less A B) : ¬less (absolute A) B := by
  rintro ⟨p,u,l⟩
  exact h ⟨p,u.1,l⟩

theorem abs_minor (h : ¬less B A) : ¬less (absolute A) (reflect B) := by
  rintro ⟨p,u,l⟩
  exact reflect_order h ⟨p,u.2,l⟩

theorem peak_step (h : less (score2 C D) (score2 A B))
    (a : ¬less A origin) (b : ¬less origin B)
    (u : A ≡ₚ (C ⊞ X)) (v : D ≡ₚ (X ⊞ B)) : ¬¬less origin X := by
  intro f
  have p : ¬less C A := fun z => grow_sum (fun e => CutHost.asymm e e) f
    ((replace_order (back (plus_zero C)) u).mp z)
  have q : ¬less B D := fun z => grow_sum f (fun e => CutHost.asymm e e)
    ((replace_order (back (zero_plus B)) v).mp z)
  exact grow_sum (abs_major p) (abs_minor q)
    ((replace_order (identity _) (plus_congr (split_positive a).2.2 (split_negative b).2.2)).mp h)

theorem peak_step_back (h : less (score2 C D) (score2 A B))
    (a : ¬less A origin) (b : ¬less origin B)
    (u : C ≡ₚ (A ⊞ X)) (v : B ≡ₚ (X ⊞ D)) : ¬¬less X origin := by
  intro f
  have p : ¬less C A := fun z => grow_sum (fun e => CutHost.asymm e e) f
    ((replace_order u (back (plus_zero A))).mp z)
  have q : ¬less B D := fun z => grow_sum f (fun e => CutHost.asymm e e)
    ((replace_order v (back (zero_plus D))).mp z)
  exact grow_sum (abs_major p) (abs_minor q)
    ((replace_order (identity _) (plus_congr (split_positive a).2.2 (split_negative b).2.2)).mp h)

theorem peak_opposite (h : less (absolute X) (score2 A B)) (j : X ≡ₚ (A ⊞ B))
    (p : (¬less A origin) → (¬less origin B) → False)
    (q : (¬less B origin) → (¬less origin A) → False) : False := by
  refine order_cases A origin (fun a => order_cases B origin (fun b => ?_) (p a))
    (fun a => order_cases B origin (fun b => q b a) (fun b => ?_))
  · have t := via (plus_congr (split_positive a).2.2 (split_positive b).2.2) (back j)
    exact abs_major (fun e => CutHost.asymm e e) ((replace_order (identity _) t).mp h)
  have t := via (plus_congr (split_negative a).2.2 (split_negative b).2.2)
    (via (commute _ _) (via (back (swap_gap A (reflect B)))
      (reflected (via (plus_congr (identity _) (double_reverse _)) (back j)))))
  exact abs_minor (fun e => CutHost.asymm e e) ((replace_order (identity _) t).mp h)

#print axioms peak_step
#print axioms peak_step_back
#print axioms peak_opposite
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
