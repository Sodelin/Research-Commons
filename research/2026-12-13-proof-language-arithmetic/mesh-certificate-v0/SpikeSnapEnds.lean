import SpikeShellSnap
import SpikeSeamUnique
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open RateGate (Ready)
local infix:50 " ≡ₚ " => CutHost.Same
local infixl:65 " ⊞ " => plusPoint
variable {F : Data} {A B L M R : Point}

theorem norm_zero : absolute origin ≡ₚ origin :=
  (split_positive (A:=origin) (fun e => CutHost.asymm e e)).2.2

theorem score_end (P : Point) : score2 P origin ≡ₚ absolute P :=
  via (plus_congr (identity _) norm_zero) (plus_zero _)

theorem peak_right_end (w : Ready (ordinary F A B)) (s : Ready (ordinary F L B))
    (a : less A L) (x : less L M) (y : less M B)
    (l : less (variation (cutAt a (CutHost.trans x y)) w)
      (variation (cutAt (CutHost.trans a x) y) w)) :
    ¬¬ Mixed s := by
  intro notMix
  let u := first_part w (.leaf (CutHost.trans a x)) (.leaf y)
  let v := last_part w (.leaf (CutHost.trans a x)) (.leaf y)
  let c := first_part w (.leaf a) (.leaf (CutHost.trans x y))
  let d := last_part w (.leaf a) (.leaf (CutHost.trans x y))
  let i := first_part s (.leaf x) (.leaf y)
  let j := last_part s (.leaf x) (.leaf y)
  change less (score2 (integral c) (integral d)) (score2 (integral u) (integral v)) at l
  have t := variation_lower (cutAt a (CutHost.trans x y)) w
  have z := (CutHost.cotrans l (absolute (integral w))).resolve_left t
  have r := (replace_order (back (score_end _)) (identity _)).mp z
  have pi (test : Point → Prop) (h : test (integral i)) : Piece F L B test :=
    ⟨L,M,fun e => CutHost.asymm e e,CutHost.asymm y,i,h⟩
  have pj (test : Point → Prop) (h : test (integral j)) : Piece F L B test :=
    ⟨M,B,CutHost.asymm x,fun e => CutHost.asymm e e,j,h⟩
  refine peak_opposite z (integral_sum w u v) ?_ ?_
  · intro p q
    apply peak_step l p q (integral_sum u c i) (integral_sum d i v)
    intro e
    apply peak_step_back r p q (integral_sum w u j) (back (plus_zero (integral j)))
    intro h
    exact notMix (changes_mixed s ⟨pi (less origin) e,pj (fun Z => less Z origin) h⟩)
  intro p q
  have l' := (replace_order (score_swap _ _) (score_swap _ _)).mp l
  have r' := (replace_order (score_swap _ _) (score_swap _ _)).mp r
  apply peak_step r' p q (via (back (plus_zero (integral j))) (commute _ _))
    (via (integral_sum w u j) (commute _ _))
  intro e
  apply peak_step_back l' p q (via (integral_sum d i v) (commute _ _))
    (via (integral_sum u c i) (commute _ _))
  intro h
  exact notMix (changes_mixed s ⟨pj (less origin) e,pi (fun Z => less Z origin) h⟩)

theorem peak_left_end (w : Ready (ordinary F A B)) (s : Ready (ordinary F A R))
    (x : less A M) (y : less M R) (b : less R B)
    (r : less (variation (cutAt (CutHost.trans x y) b) w)
      (variation (cutAt x (CutHost.trans y b)) w)) :
    ¬¬ Mixed s := by
  intro notMix
  let u := first_part w (.leaf x) (.leaf (CutHost.trans y b))
  let v := last_part w (.leaf x) (.leaf (CutHost.trans y b))
  let f := first_part w (.leaf (CutHost.trans x y)) (.leaf b)
  let g := last_part w (.leaf (CutHost.trans x y)) (.leaf b)
  let i := first_part s (.leaf x) (.leaf y)
  let j := last_part s (.leaf x) (.leaf y)
  change less (score2 (integral f) (integral g)) (score2 (integral u) (integral v)) at r
  have t := variation_lower (cutAt (CutHost.trans x y) b) w
  have z := (CutHost.cotrans r (absolute (integral w))).resolve_left t
  have l := (replace_order (back (via (score_swap origin _) (score_end _))) (identity _)).mp z
  have pi (test : Point → Prop) (h : test (integral i)) : Piece F A R test :=
    ⟨A,M,fun e => CutHost.asymm e e,CutHost.asymm y,i,h⟩
  have pj (test : Point → Prop) (h : test (integral j)) : Piece F A R test :=
    ⟨M,R,CutHost.asymm x,fun e => CutHost.asymm e e,j,h⟩
  refine peak_opposite z (integral_sum w u v) ?_ ?_
  · intro p q
    apply peak_step l p q (back (zero_plus (integral i))) (integral_sum w i v)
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
  apply peak_step_back l' p q (via (integral_sum w i v) (commute _ _))
    (via (back (zero_plus (integral i))) (commute _ _))
  intro h
  exact notMix (changes_mixed s ⟨pj (less origin) e,pi (fun Z => less Z origin) h⟩)

#print axioms peak_right_end
#print axioms peak_left_end
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
