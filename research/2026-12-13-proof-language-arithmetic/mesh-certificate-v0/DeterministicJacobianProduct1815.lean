import JacobianDensityProjection1815
set_option autoImplicit false
namespace DeterministicJacobianProduct
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open AdjacentSplice (Same same_trans)
open RealLinear (mul)
open GaugeReplay (carryAdd)
open SignedOrderCore PairArithmetic
open PolynomialWidth (Pull)
open MixedJacobianIntegral (flat Jacobian)
open WindowSlope (le)
open CutAudit (lt)
open ClosureTag (Inside)
open CutHost (Point)
open NamedGraph (Agree)
open OrdinaryFreeSeam (Integrates)
open IntrinsicDirectedAnchor (intrinsic)
open SecantProduct (Control)
open RelationalPullComposition (AliasStable)

def product (f d e : Value→Value) (x : Value) : Value := mul (d x) (e (f x))

private theorem assoc_m (x y z : Value) : mul (mul x y) z=mul x (mul y z) := by
  dsimp only [mul]; congr 1 <;> exact slide _ _ _

/-- A deterministic alias-stable outer Jacobian gives exactly the product
    weight. Reverse certification uses an actual intermediate rational
    coordinate f(t) and its matching ordinate, not independent projections. -/
theorem tags (f g d e : Value→Value) (E : AliasStable e) (G : Graph) (t w : Value) :
    flat f g d e G t w ↔ Pull (fun x=>g (f x)) (product f d e) G t w := by
  constructor
  · rintro ⟨z,u,g,h,y,v,p,a,b⟩
    have a' : Same v (mul (e (f t)) u) :=
      same_trans a (CubicTiltFTC.prod (E _ _ p).symm rfl)
    have q := same_trans b (CubicTiltFTC.prod (show Same (d t) (d t) from rfl) a')
    rw [←assoc_m] at q
    exact ⟨z,u,g,h,q⟩
  · rintro ⟨z,u,g,h,p⟩
    change Same w (mul (mul (d t) (e (f t))) u) at p
    rw [assoc_m] at p
    exact ⟨z,u,g,h,f t,mul (e (f t)) u,rfl,rfl,p⟩

theorem polynomial_deriv (A : Value) (l : List PolynomialWidth.Term) :
    AliasStable (PolynomialWidth.deriv A l) := by
  intro x y s
  induction l with
  | nil => exact rfl
  | cons p ps ih => exact carryAdd (CubicTiltFTC.prod (PowerTagError.derivative_alias (p.offset+1) s) rfl) ih

private theorem dense_iff {A B : Graph} {a b : Value}
    (E : ∀ t v, le a t → le t b → (A t v ↔ B t v)) : Dense A a b ↔ Dense B a b := by
  have transfer {A B : Graph} (E : ∀ t v, le a t → le t b → A t v → B t v) (S : Dense A a b) :
      Dense B a b := by
    intro t l r a b lt' tr
    obtain ⟨z,w,az,zb,lz,zr,h⟩ := S t l r a b lt' tr
    exact ⟨z,w,az,zb,lz,zr,E z w az zb h⟩
  exact ⟨transfer (fun t v a b=>(E t v a b).mp),transfer (fun t v a b=>(E t v a b).mpr)⟩

theorem double_density {f g d e : Value→Value} {a b : Value} {G : Graph}
    (F : DecreasingCofinalChart.Chart f a b) (H : DecreasingCofinalChart.Chart g (f b) (f a)) (E : AliasStable e) :
    Dense (Pull f d (Pull g e G)) a b ↔ Dense (Pull (fun x=>g (f x)) (product f d e) G) a b :=
  dense_iff (fun t v a b=>(ReversedJacobianIntegral.legal_double F H t v a b).trans (tags f g d e E G t v))

private theorem ready {G : Graph} {a b : Value} {X Y : Point} (p : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) : CalibrationCharacterization.Ready (intrinsic G x y) :=
  IntrinsicDirectedAnchor.ready (IntrinsicDirectedAnchor.anchor_left a)
    (OneSidedTagObstruction.flat_integrates (IntrinsicDirectedAnchor.anchor_left a) (MovingWindow.atom 0)) p x y

theorem double_rooted {f g d e : Value→Value} {S T : Value→Value→Value} {a b : Value} {M C N B : Int}
    (F : DecreasingCofinalChart.Chart f a b) (H : DecreasingCofinalChart.Chart g (f b) (f a))
    (p : Control f S d a b M C) (q : Control g T e (f b) (f a) N B) (ab : lt a b)
    (E : AliasStable e) {G : Graph}
    (g0 : Integrates G (g (f a)) (g (f b))) (src : Dense (Pull (fun x=>g (f x)) (product f d e) G) a b)
    {U V : Point} (u : Inside (g (f a)) (g (f b)) U) (v : Inside (g (f a)) (g (f b)) V) :
    let l := DecreasingCofinalChart.inverse_inside H u
    let r := DecreasingCofinalChart.inverse_inside H v
    Integrates (Pull (fun x=>g (f x)) (product f d e) G) a b ∧
    Agree (intrinsic (Pull (fun x=>g (f x)) (product f d e) G)
      (DecreasingCofinalChart.inverse_inside F l) (DecreasingCofinalChart.inverse_inside F r))
      (intrinsic G u v) := by
  let l := DecreasingCofinalChart.inverse_inside H u
  let r := DecreasingCofinalChart.inverse_inside H v
  let x := DecreasingCofinalChart.inverse_inside F l
  let y := DecreasingCofinalChart.inverse_inside F r
  have h := JacobianDensityProjection.rooted_double F H p q ab g0 ((double_density F H E).mpr src) u v
  have I := (RelationalPullComposition.integrability (tags f g d e E G)).mp h.1
  have K := RelationalPullComposition.intrinsic_eq (fun t v=>(tags f g d e E G t v).symm) I x y
  exact ⟨I,NamedGraph.trans (ready h.1 x y).1 K h.2⟩

#print axioms tags
#print axioms polynomial_deriv
#print axioms double_density
#print axioms double_rooted
end DeterministicJacobianProduct

