import BoundedPolynomialChart1750
set_option autoImplicit false
namespace BoundedPolynomialIntegral
open ModulusZone (Value)
open WindowSlope (le area)
open AdjacentSplice (Same same_trans)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open CubicCellBudget (width area_width)
open OptionalTailBudget (AbsAtMost abs_add)
open FiniteIntervalBounds (Bounded)
open GaugeReplay (carryLe carryAdd carryArea)
open WindowPacket (neg_same)
open CubicTiltFTC (prod)

private theorem assoc_m (a b c : Value) : mul (mul a b) c=mul a (mul b c) := by
  dsimp only [mul]; congr 1 <;> exact slide _ _ _

private theorem comm_m (a b : Value) : mul a b=mul b a := by
  dsimp only [mul]; congr 1 <;> exact timesComm _ _

private theorem mass (x y p u : Value) :
    Same (area x y (mul p u)) (mul (area x y p) u) := by
  refine same_trans (area_width x y _) ?_
  rw [←assoc_m]
  exact prod (area_width x y p).symm rfl

private theorem width_nonneg {x y : Value} (h : lt x y) : 0≤(width x y).v := by
  dsimp only [width,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [RationalProgram.nt,←Int.sub_eq_add_neg]
  exact weak ((gap _ _).mp h)
private theorem times_nonneg {x y : Int} (hx : 0≤x) (hy : 0≤y) : 0≤x*y := by
  by_cases z : 0<x
  · have p := scale z hy
    rwa [timesComm x 0,zeroTimes] at p
  rw [anti (order z) hx,zeroTimes]
  exact refl _

variable {bound : Int}
open PolynomialWidth (Term eval sec deriv Pull)
theorem signed_cell {P D : Value→Value} {S : Value→Value→Value} {C B : Int}
    (h : BoundedPolynomialTangent.Tilt bound P S D C) {x y t u : Value} (hB : 0≤B) (hu : Bounded B u)
    (ax : le (atom 0) x) (yb : le y (atom bound)) (xy : lt x y) (xt : le x t) (ty : le t y) :
    AbsAtMost (area x y (mul (width x y) (atom (C*B))))
      (area x y (mul (add (S x y) (neg (D t))) u)) := by
  have p := h.error x y t ax yb xy xt ty
  have wp : 0≤(mul (width x y) (atom C)).v := times_nonneg (width_nonneg xy) h.rate
  obtain ⟨l,r⟩ := SquareBoundedSubstitution.abs_mul_int hB wp p hu
  rw [assoc_m] at l r
  change le _ (mul (width x y) (atom (C*B))) at l r
  have sign : Spike.Stack.Twin.Secant.Strip.Survey.Directed.Sign neg := .inr rfl
  exact ⟨Spike.Stack.Twin.Secant.Strip.increase xy l,
    (Spike.Stack.Twin.Secant.Strip.Survey.Directed.Sign.weight sign _ _ _).symm ▸
      Spike.Stack.Twin.Secant.Strip.increase xy r⟩

theorem balance {P D : Value→Value} {S : Value→Value→Value} {C : Int}
    (h : BoundedPolynomialTangent.Tilt bound P S D C) (x y t u : Value) :
    Same (add (area x y (mul (D t) u)) (area x y (mul (add (S x y) (neg (D t))) u))) (area (P x) (P y) u) := by
  have A := carryAdd (show Same (mul (D t) u) (mul (D t) u) from rfl) (QuadraticTiltFTC.dist (S x y) (D t) u)
  rw [←Spike.Stack.assoc] at A
  have B := same_trans A (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel (mul (D t) u) (mul (S x y) u))
  exact same_trans (GaugeLedger.linear _ _ _ _).symm
    (same_trans (carryArea rfl rfl B) (same_trans (mass _ _ _ _)
      (same_trans (prod (h.exact_increment x y) rfl) (area_width _ _ _).symm)))

open RationalDensity (Graph Dense)
open AdjacentSplice (Sat)
open Spike.Stack (transV)
open PowerIntegral (Enclosed)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open NamedGraph (Agree)

theorem cofinal {P D : Value→Value} {S : Value→Value→Value} {C B : Int}
    (h : BoundedPolynomialTangent.Tilt bound P S D C) {a b : Value} (p : le (atom 0) a ∧ lt a b ∧ le b (atom bound)) {G : Graph}
    (hB : 0≤B) (amp : ∀ t v, le a t → le t b → Sat G (P t) v → Bounded B v) :
    MonotoneMeshBudget.Cofinal P (Pull P D G) G a b := by
  intro m hm
  let r := SquareWidthRank.rank (C*B) m
  refine ⟨r,SquareWidthRank.rank_pos (times_nonneg h.rate hB) hm,?_⟩
  rintro x y t v ax yb xy fine xt ty ⟨z,u,g,e,s⟩
  have tag : Sat G (P t) u := ⟨z,u,g,e.symm,rfl⟩
  obtain ⟨l,r⟩ := signed_cell h hB (amp _ _ (transV ax xt) (transV ty yb) tag)
    (transV p.1 ax) (transV yb p.2.2) xy xt ty
  let L := area x y v
  let R := area (P x) (P y) u
  let E := area x y (mul (add (S x y) (neg (D t))) u)
  let A := area x y (LengthWeightedGrid.inverse_rank m hm)
  have c : Same (add L E) R :=
    same_trans (carryAdd (carryArea rfl rfl s) rfl) (balance h x y t u)
  have q := Spike.Stack.Twin.Secant.Strip.increase xy (SquareWidthRank.budget hm xy fine)
  have e : le E A := transV l q
  have f : le (neg E) A := transV r q
  have H : Same (add (add L E) (neg E)) L := by
    rw [Spike.Stack.symV L E]
    exact Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel E L
  exact ⟨u,tag,carryLe H (carryAdd c rfl) (Spike.Stack.monotone (add L E) f),
    carryLe c rfl (Spike.Stack.monotone L e)⟩

theorem automatic_budget {P D : Value→Value} {S : Value→Value→Value} {C : Int}
    (h : BoundedPolynomialTangent.Tilt bound P S D C) {a b : Value} (p : le (atom 0) a ∧ lt a b ∧ le b (atom bound)) {G : Graph}
    (geo : CofinalMeshBudget.Geometry P a b) (g : Integrates G (P a) (P b)) :
    MonotoneMeshBudget.Cofinal P (Pull P D G) G a b := by
  obtain ⟨B,hB,amp⟩ := IntegralOrdinateBound.bounded g
  refine cofinal h p hB ?_
  rintro t v a' b' ⟨z,u,r,e,w⟩
  have l := geo.1.1 a t (refl _) a' b'
  have r' := geo.1.1 t b a' b' (refl _)
  obtain ⟨lo,hi⟩ := amp z u (carryLe rfl e.symm l) (carryLe e.symm rfl r') r
  exact ⟨carryLe rfl w lo,carryLe w rfl hi⟩

theorem rational_recover {P D : Value→Value} {S : Value→Value→Value} {C : Int}
    (h : BoundedPolynomialTangent.Tilt bound P S D C) {a b : Value} (p : le (atom 0) a ∧ lt a b ∧ le b (atom bound)) {G : Graph}
    (geo : CofinalMeshBudget.Geometry P a b) (g : Integrates G (P a) (P b))
    (d : Dense (Pull P D G) a b) :
    Integrates (Pull P D G) a b ∧ Agree (ordinary (Pull P D G) a b) (ordinary G (P a) (P b)) :=
  CofinalMeshBudget.recover geo (automatic_budget h p geo g) p.2.1
    (OrdinaryTag.supply.mpr ⟨p.2.1,d⟩) g


open CutHost (Point)
open ClosureTag (Inside)
open CofinalChart (inverse_inside)
open IntrinsicDirectedAnchor (intrinsic)
open NonnegativePolynomialChart (Nonnegative Active)
theorem rooted (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l) (act : Active A l)
    {a b : Value} (ha : 0<a.v) (ab : lt a b)
    {G : Graph} (g : Integrates G (eval C A l a) (eval C A l b))
    (d : PolynomialChartSubstitution.PreimageDense (eval C A l) G a b)
    {U V : Point} (u : Inside (eval C A l a) (eval C A l b) U)
    (v : Inside (eval C A l a) (eval C A l b) V) :
    let c := BoundedPolynomialChart.optimal_chart C A l hA H act ha ab
    Agree (intrinsic (Pull (eval C A l) (deriv A l) G) (inverse_inside c u) (inverse_inside c v)) (intrinsic G u v) := by
  let c := BoundedPolynomialChart.optimal_chart C A l hA H act ha ab
  let B := FiniteScalarModulus.major b
  have hb := FiniteScalarModulus.major_bounds b
  have p : le (atom 0) a ∧ lt a b ∧ le b (atom B) :=
    ⟨PositivePolynomialInterval.positive_left ha,ab,hb.2.2⟩
  exact CofinalChartIntegral.rooted_order_free c ab
    (automatic_budget (BoundedPolynomialTangent.computed hb.1 C A l) p (CofinalChartIntegral.geometry c) g)
    (OrdinaryTag.supply.mpr ⟨ab,PolynomialChartSubstitution.density.mpr d⟩) g u v

#print axioms cofinal
#print axioms automatic_budget
#print axioms rational_recover
#print axioms rooted
end BoundedPolynomialIntegral

