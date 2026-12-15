import ReversedJacobianIntegral1815
set_option autoImplicit false
namespace JacobianDensityProjection
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same)
open WindowSlope (le)
open CutAudit (lt)
open RelationalTail (Sep)
open MovingWindow (Near)
open OrientedCut (neg involution)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryLe carryLt)
open PolynomialWidth (Pull)
open SecantProduct (Control)
open OrdinaryFreeSeam (Integrates)
open CutHost (Point)
open ClosureTag (Inside)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)

def Projects (f : Value→Value) (A B : Graph) :=
  ∀ t v, A t v → ∃ y w,B y w ∧ Same (f t) y

private theorem sep_grow {j k : Int} (hj : 0<j) (e : j≤k) {x y : Value} (p : Sep j x y) :
    Sep k x y := tri p (rightScale ((gap _ _).mp (RelationalTail.pos hj p)) e)

private theorem neighborhood {l t r : Value} (a : lt l t) (b : lt t r) :
    ∃ j : Int, 0<j ∧ ∀ x, Near j x t → lt l x ∧ lt x r := by
  let j := l.d*t.d
  let k := t.d*r.d
  have hj := mulPos l.pos t.pos
  have hk := mulPos t.pos r.pos
  have p := FiniteModulusSum.int_sum j k hj hk
  have h : 0<j+k := tri hj p.1
  have a' := sep_grow hj p.1 (AffineTiltFTC.strict_sep a)
  have b' := sep_grow hk p.2 (AffineTiltFTC.strict_sep b)
  refine ⟨j+k,h,fun x n=>⟨?_,?_⟩⟩
  · apply (gap _ _).mpr
    by_cases p : l.v*x.d < x.v*l.d
    · exact (gap _ _).mp p
    exact False.elim (n.1 (CutMesh.left h (order p) a'))
  · by_cases p : x.v*r.d < r.v*x.d
    · exact p
    exact False.elim (n.2 (CutMesh.right h (order p) b'))

theorem increasing {f : Value→Value} {a b : Value} (c : CofinalChart.Chart f a b)
    {A B : Graph} (P : Projects f A B) (d : Dense A a b) : Dense B (f a) (f b) := by
  intro t l r at' tb lt' tr
  obtain ⟨j,hj,K⟩ := neighborhood lt' tr
  obtain ⟨x,bx,rx⟩ := CofinalChart.approximate c hj at' tb
  obtain ⟨lx,xr⟩ := K (f x) rx
  obtain ⟨i,hi,I⟩ := neighborhood lx xr
  obtain ⟨k,hk,C⟩ := CofinalChart.upper c hi
  have self : Near k x x :=
    ⟨fun p=>noLt (refl _) (RelationalTail.pos hk p),fun p=>noLt (refl _) (RelationalTail.pos hk p)⟩
  obtain ⟨p,q⟩ := (GaugeBalls.interval hk).mpr self
  obtain ⟨y,v,ay,yb,xy,yx,H⟩ := d x _ _ bx.1 bx.2 p q
  have n : Near k y x := (GaugeBalls.interval hk).mp ⟨xy,yx⟩
  obtain ⟨yl,yr⟩ := I (f y) (C y x ⟨ay,yb⟩ bx n)
  obtain ⟨u,w,h,e⟩ := P y v H
  exact ⟨u,w,carryLe rfl e (c.weak_order a y (refl _) ay yb),
    carryLe e rfl (c.weak_order y b ay yb (refl _)),
    carryLt rfl e yl,carryLt e rfl yr,h⟩

theorem decreasing {f : Value→Value} {a b : Value} (c : DecreasingCofinalChart.Chart f a b)
    {A B : Graph} (P : Projects f A B) (d : Dense A a b) : Dense B (f b) (f a) := by
  let B' : Graph := fun t v=>B (neg t) v
  have S : Projects (fun x=>neg (f x)) A B' := by
    intro x v h
    obtain ⟨z,w,p,e⟩ := P x v h
    exact ⟨neg z,w,by unfold B';rw [involution];exact p,WindowPacket.neg_same e⟩
  have R := increasing (DecreasingCofinalChart.increasing c) S d
  intro t l r at' tb lt' tr
  obtain ⟨z,v,a,zr,lz,zu,p⟩ := R (neg t) (neg r) (neg l)
    (DecreasingCofinalChart.neg_le tb) (DecreasingCofinalChart.neg_le at')
    (DecreasingCofinalChart.neg_lt tr) (DecreasingCofinalChart.neg_lt lt')
  have a' := DecreasingCofinalChart.neg_le zr
  have b' := DecreasingCofinalChart.neg_le a
  have l' := DecreasingCofinalChart.neg_lt zu
  have r' := DecreasingCofinalChart.neg_lt lz
  rw [involution] at a' b' l' r'
  exact ⟨neg z,v,a',b',l',r',p⟩

theorem pull_projects (f d : Value→Value) (B : Graph) : Projects f (Pull f d B) B :=
  fun _ _ ⟨z,u,h,e,_⟩=>⟨z,u,h,e⟩

open IntrinsicDirectedAnchor (intrinsic)
open MixedJacobianIntegral (flat)
theorem rooted_double {f g d e : Value→Value} {S T : Value→Value→Value} {a b : Value} {M C N B : Int}
    (F : DecreasingCofinalChart.Chart f a b) (H : DecreasingCofinalChart.Chart g (f b) (f a))
    (p : Control f S d a b M C) (q : Control g T e (f b) (f a) N B) (ab : lt a b) {G : Graph}
    (g0 : Integrates G (g (f a)) (g (f b))) (src : Dense (Pull f d (Pull g e G)) a b)
    {U V : Point} (u : Inside (g (f a)) (g (f b)) U) (v : Inside (g (f a)) (g (f b)) V) :
    let l := DecreasingCofinalChart.inverse_inside H u
    let r := DecreasingCofinalChart.inverse_inside H v
    Integrates (flat f g d e G) a b ∧
    Agree (intrinsic (flat f g d e G) (DecreasingCofinalChart.inverse_inside F l) (DecreasingCofinalChart.inverse_inside F r))
      (intrinsic G u v) :=
  ReversedJacobianIntegral.rooted_double F H p q ab g0 (decreasing F (pull_projects f d _) src) src u v

theorem rooted_up_then_down {f g d e : Value→Value} {S T : Value→Value→Value} {a b : Value} {M C N B : Int}
    (F : CofinalChart.Chart f a b) (H : DecreasingCofinalChart.Chart g (f a) (f b))
    (p : Control f S d a b M C) (q : Control g T e (f a) (f b) N B) (ab : lt a b) {G : Graph}
    (g0 : Integrates G (g (f b)) (g (f a))) (src : Dense (Pull f d (Pull g e G)) a b)
    {U V : Point} (u : Inside (g (f b)) (g (f a)) U) (v : Inside (g (f b)) (g (f a)) V) :
    let l := DecreasingCofinalChart.inverse_inside H u
    let r := DecreasingCofinalChart.inverse_inside H v
    Integrates (flat f g d e G) a b ∧
    Agree (intrinsic (flat f g d e G) (CofinalChart.inverse_inside F l) (CofinalChart.inverse_inside F r))
      (intrinsic G u v) :=
  ReversedJacobianIntegral.rooted_up_then_down F H p q ab g0 (increasing F (pull_projects f d _) src) src u v

theorem rooted_down_then_up {f g d e : Value→Value} {S T : Value→Value→Value} {a b : Value} {M C N B : Int}
    (F : DecreasingCofinalChart.Chart f a b) (H : CofinalChart.Chart g (f b) (f a))
    (p : Control f S d a b M C) (q : Control g T e (f b) (f a) N B) (ab : lt a b) {G : Graph}
    (g0 : Integrates G (g (f b)) (g (f a))) (src : Dense (Pull f d (Pull g e G)) a b)
    {U V : Point} (u : Inside (g (f b)) (g (f a)) U) (v : Inside (g (f b)) (g (f a)) V) :
    let l := CofinalChart.inverse_inside H u
    let r := CofinalChart.inverse_inside H v
    Integrates (flat f g d e G) a b ∧
    Agree (intrinsic (flat f g d e G) (DecreasingCofinalChart.inverse_inside F l) (DecreasingCofinalChart.inverse_inside F r))
      (intrinsic G u v) :=
  MixedJacobianIntegral.rooted F H p q ab g0 (decreasing F (pull_projects f d _) src) src u v

#print axioms rooted_down_then_up
#print axioms increasing
#print axioms decreasing
#print axioms rooted_double
#print axioms rooted_up_then_down
end JacobianDensityProjection

