import SpikeLadderSelect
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


private theorem reflect_lt {X Y : Point} : less X Y → less (reflect Y) (reflect X) :=
  by
  rintro ⟨p,a,b⟩
  refine ⟨OrientedCut.neg p, ?_, ?_⟩
  · change Y.L (OrientedCut.neg (OrientedCut.neg p))
    rw [OrientedCut.involution]
    exact b
  change X.U (OrientedCut.neg (OrientedCut.neg p))
  rw [OrientedCut.involution]
  exact a

private theorem revsum (A B : Point) : reflect (A ⊞ B) ≡ₚ (reflect A ⊞ reflect B) :=
  via (reflected (plus_congr (identity _) (back (double_reverse B))))
    (via (swap_gap A (reflect B)) (commute _ _))

private theorem abs_rev (A : Point) : absolute (reflect A) ≡ₚ absolute A :=
  fun p => ⟨
    ⟨fun a=>a.elim Or.inr (fun b=>.inl ((double_reverse A p).1.mp b)),
      fun a=>a.elim (fun b=>.inr ((double_reverse A p).1.mpr b)) Or.inl⟩,
    ⟨fun a=>⟨(double_reverse A p).2.mp a.2,a.1⟩,fun a=>⟨a.2,(double_reverse A p).2.mpr a.1⟩⟩⟩

private theorem abs_congr {A B : Point} (h : A ≡ₚ B) : absolute A ≡ₚ absolute B :=
  fun p => ⟨⟨Or.imp (h p).1.mp (reflected h p).1.mp,Or.imp (h p).1.mpr (reflected h p).1.mpr⟩,
    ⟨fun a=>⟨(h p).2.mp a.1,(reflected h p).2.mp a.2⟩,
      fun a=>⟨(h p).2.mpr a.1,(reflected h p).2.mpr a.2⟩⟩⟩

private theorem dominant {X Y S : Point} (h : S ≡ₚ (X ⊞ Y))
    (a : less (absolute X) (absolute Y)) (b : less origin Y) : less origin S := by
  have e := (replace_order (identity _) (split_positive (CutHost.asymm b)).2.2).mp a
  have g : ¬less (absolute X) (reflect X) := by
    rintro ⟨p,u,l⟩
    exact (reflect X).core.apart p l u.2
  exact CutHost.left.mpr ((h _).1.mpr
    (((commute X Y _).1.mpr (positive_sum.mpr ((CutHost.cotrans e _).resolve_left g)))))

theorem crossing_opposed : Opposed (integral (L.one_shell 1)) (integral (L.retained c.inner c.bound)) := by
  let x := integral (L.prefixReady 2)
  let y := integral (L.one_shell 1)
  let s := integral (L.prefixReady 1)
  have q := integral_sum (L.prefixReady 1) (L.prefixReady 2) (L.one_shell 1)
  have g : less (absolute x) (absolute y) := (replace_order (back (L.prefix_norm 2))
    (back (L.shell_norm_sum 1))).mp
      ((replace_order (plus_zero _) (identity _)).mp (strict_right _ (L.positive_reading 1)))
  have e := L.full_shell_sign 1 (L.one_shell 1) (fun t=>CutHost.asymm t t) (fun t=>CutHost.asymm t t)
  have t := L.retained_opposition c.inner c.bound
  cases p : L.polarity 1 with
  | true =>
    have a := dominant q g (e.1 p)
    exact .inr ⟨CutHost.asymm (e.1 p),t.elim (fun u=>False.elim (u.1 a)) And.right⟩
  | false =>
    have z := (replace_order (back (abs_rev x)) (back (abs_rev y))).mp g
    have f := via (reflected q) (revsum x y)
    have a : less origin (reflect s) :=
      dominant f z ((replace_order (via (reflect_rational (MovingWindow.atom 0)) (stock_rat rfl)) (identity _)).mp
        (reflect_lt (e.2 p)))
    have b : less s origin :=
      (replace_order (double_reverse s) (via (reflect_rational (MovingWindow.atom 0)) (stock_rat rfl))).mp
        (reflect_lt a)
    exact .inl ⟨CutHost.asymm (e.2 p),t.elim And.right (fun u=>False.elim (u.1 b))⟩

private theorem opposite_norm {X Y Z : Point} (e : Z ≡ₚ (X ⊞ Y)) (o : Opposed X Y) :
    absolute Z ≡ₚ absolute (absolute X ⊞ reflect (absolute Y)) := by
  cases o with
  | inl h =>
    -- Here X is nonpositive; reverse the sum.
    have a := via (reflected e) (revsum X Y)
    have b := plus_congr (back (split_negative h.1).2.2) (reflected (back (split_positive h.2).2.2))
    exact via (back (abs_rev Z)) (abs_congr (via a b))
  | inr h =>
    exact abs_congr (via e (plus_congr (back (split_positive h.1).2.2)
      (via (back (double_reverse Y)) (reflected (back (split_negative h.2).2.2)))))

theorem crossing_cost :
    absolute (integral c.second) ≡ₚ absolute ((L.reading 2 ⊞ L.reading 1) ⊞ reflect c.m) :=
  via (opposite_norm (integral_sum c.second (L.one_shell 1) (L.retained c.inner c.bound))
    c.crossing_opposed) (abs_congr (plus_congr (L.shell_norm_sum 1) (identity _)))

#print axioms crossing_opposed
#print axioms crossing_cost
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
