import SpikeSnapCore
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
local infix:50 " ≡ₚ " => CutHost.Same
local infixl:65 " ⊞ " => plusPoint
variable {F : Data} {A B L M R : Point}

def cutAt (a : less A M) (b : less M B) : Division A B := .join (.leaf a) (.leaf b)

/-- A strictly better interior cut forces a sign change in the bracket,
    hence a strict gap between absolute net and total mass there. -/
theorem peak_mixed (w : Ready (ordinary F A B)) (s : Ready (ordinary F L R))
    (a : less A L) (x : less L M) (y : less M R) (b : less R B)
    (l : less (variation (cutAt a (CutHost.trans x (CutHost.trans y b))) w)
      (variation (cutAt (CutHost.trans a x) (CutHost.trans y b)) w))
    (r : less (variation (cutAt (CutHost.trans (CutHost.trans a x) y) b) w)
      (variation (cutAt (CutHost.trans a x) (CutHost.trans y b)) w)) :
    ¬¬ Mixed s := by
  intro notMix
  let u := first_part w (.leaf (CutHost.trans a x)) (.leaf (CutHost.trans y b))
  let v := last_part w (.leaf (CutHost.trans a x)) (.leaf (CutHost.trans y b))
  let c := first_part w (.leaf a) (.leaf (CutHost.trans x (CutHost.trans y b)))
  let d := last_part w (.leaf a) (.leaf (CutHost.trans x (CutHost.trans y b)))
  let f := first_part w (.leaf (CutHost.trans (CutHost.trans a x) y)) (.leaf b)
  let g := last_part w (.leaf (CutHost.trans (CutHost.trans a x) y)) (.leaf b)
  let i := first_part s (.leaf x) (.leaf y)
  let j := last_part s (.leaf x) (.leaf y)
  change less (score2 (integral c) (integral d)) (score2 (integral u) (integral v)) at l
  change less (score2 (integral f) (integral g)) (score2 (integral u) (integral v)) at r
  have t := variation_lower (cutAt a (CutHost.trans x (CutHost.trans y b))) w
  have z := (CutHost.cotrans l (absolute (integral w))).resolve_left t
  have pi (test : Point → Prop) (h : test (integral i)) : Piece F L R test :=
    ⟨L,M,fun e => CutHost.asymm e e,CutHost.asymm y,i,h⟩
  have pj (test : Point → Prop) (h : test (integral j)) : Piece F L R test :=
    ⟨M,R,CutHost.asymm x,fun e => CutHost.asymm e e,j,h⟩
  refine peak_opposite z (integral_sum w u v) ?_ ?_
  · intro p q
    apply peak_step l p q (integral_sum u c i) (integral_sum d i v)
    intro e
    apply peak_step_back r p q (integral_sum f u j) (integral_sum v j g)
    intro h
    exact notMix (changes_mixed s ⟨pi (less origin) e,pj (fun Z => less Z origin) h⟩)
  intro p q
  have l' := (replace_order (score_swap _ _) (score_swap _ _)).mp l
  have r' := (replace_order (score_swap _ _) (score_swap _ _)).mp r
  apply peak_step r' p q (via (integral_sum v j g) (commute _ _))
    (via (integral_sum f u j) (commute _ _))
  intro e
  apply peak_step_back l' p q (via (integral_sum d i v) (commute _ _))
    (via (integral_sum u c i) (commute _ _))
  intro h
  exact notMix (changes_mixed s ⟨pj (less origin) e,pi (fun Z => less Z origin) h⟩)

theorem shell_snap (n : Nat) (w : Ready (ordinary wave A B))
    (a : less A (site (n+1))) (x : less (site (n+1)) M)
    (y : less M (site n)) (b : less (site n) B) :
    ¬less (sup (variation (cutAt a (CutHost.trans x (CutHost.trans y b))) w)
      (variation (cutAt (CutHost.trans (CutHost.trans a x) y) b) w))
      (variation (cutAt (CutHost.trans a x) (CutHost.trans y b)) w) := by
  rintro ⟨p,⟨u,v⟩,l⟩
  apply peak_mixed w (one_shell n) a x y b ⟨p,u,l⟩ ⟨p,v,l⟩
  exact (attained (.leaf (dyadic_decrease n)) (one_shell n)).mp (shell_attains n)

#print axioms peak_mixed
#print axioms shell_snap
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
