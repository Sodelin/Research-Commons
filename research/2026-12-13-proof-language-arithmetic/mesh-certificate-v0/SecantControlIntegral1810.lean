import AntiMonotoneSharp1805
import DecreasingIntegral1710
import RelationalPullComposition1715
set_option autoImplicit false
namespace SecantControlIntegral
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

open PolynomialWidth (Term eval sec deriv Pull)
theorem signed_cell {P D : Value→Value} {S : Value→Value→Value} {C B M : Int}
    {a b : Value} (h : SecantProduct.Control P S D a b M C) {x y t u : Value} (hB : 0≤B) (hu : Bounded B u)
    (ax : le a x) (yb : le y b) (xy : lt x y) (xt : le x t) (ty : le t y) :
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

theorem balance {P D : Value→Value} {S : Value→Value→Value} {C M : Int}
    {a b : Value} (h : SecantProduct.Control P S D a b M C) (x y t u : Value)
    (ax : le a x) (yb : le y b) (xy : lt x y) :
    Same (add (area x y (mul (D t) u)) (area x y (mul (add (S x y) (neg (D t))) u))) (area (P x) (P y) u) := by
  have A := carryAdd (show Same (mul (D t) u) (mul (D t) u) from rfl) (QuadraticTiltFTC.dist (S x y) (D t) u)
  rw [←Spike.Stack.assoc] at A
  have B := same_trans A (Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel (mul (D t) u) (mul (S x y) u))
  exact same_trans (GaugeLedger.linear _ _ _ _).symm
    (same_trans (carryArea rfl rfl B) (same_trans (mass _ _ _ _)
      (same_trans (prod (h.exact x y ax yb xy) rfl) (area_width _ _ _).symm)))

open RationalDensity (Graph Dense)
open AdjacentSplice (Sat)
open Spike.Stack (transV)
open PowerIntegral (Enclosed)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open NamedGraph (Agree)

theorem cofinal {P D : Value→Value} {S : Value→Value→Value} {C B M : Int}
    {a b : Value} (h : SecantProduct.Control P S D a b M C) {G : Graph}
    (hB : 0≤B) (amp : ∀ t v, le a t → le t b → Sat G (P t) v → Bounded B v) :
    MonotoneMeshBudget.Cofinal P (Pull P D G) G a b := by
  intro m hm
  let r := SquareWidthRank.rank (C*B) m
  refine ⟨r,SquareWidthRank.rank_pos (times_nonneg h.rate hB) hm,?_⟩
  rintro x y t v ax yb xy fine xt ty ⟨z,u,g,e,s⟩
  have tag : Sat G (P t) u := ⟨z,u,g,e.symm,rfl⟩
  obtain ⟨l,r⟩ := signed_cell h hB (amp _ _ (transV ax xt) (transV ty yb) tag)
    ax yb xy xt ty
  let L := area x y v
  let R := area (P x) (P y) u
  let E := area x y (mul (add (S x y) (neg (D t))) u)
  let A := area x y (LengthWeightedGrid.inverse_rank m hm)
  have c : Same (add L E) R :=
    same_trans (carryAdd (carryArea rfl rfl s) rfl) (balance h x y t u ax yb xy)
  have q := Spike.Stack.Twin.Secant.Strip.increase xy (SquareWidthRank.budget hm xy fine)
  have e : le E A := transV l q
  have f : le (neg E) A := transV r q
  have H : Same (add (add L E) (neg E)) L := by
    rw [Spike.Stack.symV L E]
    exact Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel E L
  exact ⟨u,tag,carryLe H (carryAdd c rfl) (Spike.Stack.monotone (add L E) f),
    carryLe c rfl (Spike.Stack.monotone L e)⟩

theorem automatic_budget {P D : Value→Value} {S : Value→Value→Value} {C M : Int}
    {a b : Value} (h : SecantProduct.Control P S D a b M C) {G : Graph}
    (geo : CofinalMeshBudget.Geometry P a b) (g : Integrates G (P a) (P b)) :
    MonotoneMeshBudget.Cofinal P (Pull P D G) G a b := by
  obtain ⟨B,hB,amp⟩ := IntegralOrdinateBound.bounded g
  refine cofinal h hB ?_
  rintro t v a' b' ⟨z,u,r,e,w⟩
  have l := geo.1.1 a t (refl _) a' b'
  have r' := geo.1.1 t b a' b' (refl _)
  obtain ⟨lo,hi⟩ := amp z u (carryLe rfl e.symm l) (carryLe e.symm rfl r') r
  exact ⟨carryLe rfl w lo,carryLe w rfl hi⟩

theorem rational_recover {P D : Value→Value} {S : Value→Value→Value} {C M : Int}
    {a b : Value} (h : SecantProduct.Control P S D a b M C) (ab : lt a b) {G : Graph}
    (geo : CofinalMeshBudget.Geometry P a b) (g : Integrates G (P a) (P b))
    (d : Dense (Pull P D G) a b) :
    Integrates (Pull P D G) a b ∧ Agree (ordinary (Pull P D G) a b) (ordinary G (P a) (P b)) :=
  CofinalMeshBudget.recover geo (automatic_budget h geo g) ab
    (OrdinaryTag.supply.mpr ⟨ab,d⟩) g


#print axioms automatic_budget
#print axioms rational_recover
end SecantControlIntegral

