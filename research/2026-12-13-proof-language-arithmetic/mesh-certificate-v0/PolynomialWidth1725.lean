import PowerIntegral
set_option autoImplicit false
namespace PolynomialWidth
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

private theorem dist (a b c : Value) :
    Same (mul (add a b) c) (add (mul a c) (mul b c)) := by
  dsimp only [Same,mul,add,AdjacentSplice.plus]
  apply anti <;> simp only [distribute,distributeLeft,slide,timesComm,switch] <;> exact refl _

private theorem eadd (a b c d : Value) :
    Same (add (add a b) (neg (add c d))) (add (add a (neg c)) (add b (neg d))) := by
  rw [Spike.Stack.negative,Spike.Stack.exchange]
  rfl

private theorem assoc_m (a b c : Value) : mul (mul a b) c=mul a (mul b c) := by
  dsimp only [mul]; congr 1 <;> exact slide _ _ _

private theorem comm_m (a b : Value) : mul a b=mul b a := by
  dsimp only [mul]; congr 1 <;> exact timesComm _ _

private theorem atom_add (p q : Int) : Same (atom (p+q)) (add (atom p) (atom q)) := by
  dsimp only [Same,atom,add,AdjacentSplice.plus]
  conv => lhs; simp only [timesComm _ 1,Int.one_mul]
  conv => rhs; simp only [timesComm _ 1,Int.one_mul]
private theorem abs_cast {A B X Y : Value} (c : Same A B) (d : Same X Y)
    (p : AbsAtMost B Y) : AbsAtMost A X :=
  ⟨carryLe d.symm c.symm p.1,carryLe (neg_same d).symm c.symm p.2⟩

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

/-- Remainder certificates count neither cells nor partitions. The rate is
    a nonnegative multiplier of the *actual local width*. -/
structure Tilt (P : Value → Value) (S : Value → Value → Value) (D : Value → Value) (C : Int) : Prop where
  rate : 0≤C
  exact_increment : ∀ x y, Same (area x y (S x y)) (add (P y) (neg (P x)))
  diagonal : ∀ x, Same (S x x) (D x)
  error : ∀ x y t, le (atom 0) x → le y (atom 1) → lt x y → le x t → le t y →
    AbsAtMost (mul (width x y) (atom C)) (add (S x y) (neg (D t)))

theorem combine {P Q D E : Value→Value} {S T : Value→Value→Value} {C M : Int}
    (h : Tilt P S D C) (k : Tilt Q T E M) :
    Tilt (fun t=>add (P t) (Q t)) (fun x y=>add (S x y) (T x y))
      (fun t=>add (D t) (E t)) (C+M) := by
  refine ⟨orderJoin h.rate k.rate,?_,fun x=>carryAdd (h.diagonal x) (k.diagonal x),?_⟩
  · intro x y
    exact same_trans (GaugeLedger.linear _ _ _ _)
      (same_trans (carryAdd (h.exact_increment x y) (k.exact_increment x y)) (eadd _ _ _ _).symm)
  · intro x y t ax yb xy xt ty
    have p := abs_add (h.error x y t ax yb xy xt ty) (k.error x y t ax yb xy xt ty)
    apply abs_cast _ (eadd _ _ _ _) p
    rw [comm_m (width x y),comm_m (width x y),comm_m (width x y)]
    exact same_trans (prod (atom_add _ _) rfl) (dist _ _ _)

theorem scale_tilt {P D : Value→Value} {S : Value→Value→Value} {C M : Int} {c : Value}
    (h : Tilt P S D C) (m : 0≤M) (w : Bounded M c) :
    Tilt (fun t=>mul (P t) c) (fun x y=>mul (S x y) c) (fun t=>mul (D t) c) (C*M) := by
  refine ⟨times_nonneg h.rate m,?_,fun x=>prod (h.diagonal x) rfl,?_⟩
  · intro x y
    exact same_trans (mass _ _ _ _) (same_trans (prod (h.exact_increment x y) rfl) (QuadraticTiltFTC.dist _ _ _))
  · intro x y t ax yb xy xt ty
    have p := SquareBoundedSubstitution.abs_mul_int m
      (times_nonneg (width_nonneg xy) h.rate) (h.error x y t ax yb xy xt ty) w
    rw [assoc_m] at p
    exact abs_cast rfl (QuadraticTiltFTC.dist _ _ _).symm p

theorem power_tilt (n : Nat) :
    Tilt (UnitPowerModulus.power (n+2)) (FinitePowerSecant.secant (n+1))
      (FinitePowerSecant.derivative (n+1)) (PowerIntegral.coefficient n) :=
  ⟨weak (mulPos (positive (n+1)) (positive n)),FinitePowerSecant.exact_increment (n+1),
    FinitePowerSecant.diagonal (n+1),fun _ _ _=>PowerTagError.actual n⟩

private theorem self_diff (x : Value) : Same (add x (neg x)) (atom 0) := by
  have h := Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel x (atom 0)
  rw [Spike.Stack.symV x (atom 0),Spike.Stack.ze] at h
  exact h

private theorem zero_mul (x : Value) : Same (mul x (atom 0)) (atom 0) := by
  dsimp only [Same,mul,atom]
  rw [timesComm x.v 0,zeroTimes,zeroTimes,zeroTimes]

private theorem neutral (x : Value) : Same (add x (atom 0)) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,Int.add_zero,timesComm x.d 1,Int.one_mul]

theorem affine_tilt (C A : Value) :
    Tilt (fun x=>add (mul x A) C) (fun _ _=>A) (fun _=>A) 0 := by
  refine ⟨refl _,?_,fun _=>rfl,?_⟩
  · intro x y
    have E := same_trans (eadd (mul y A) C (mul x A) C)
      (same_trans (carryAdd rfl (self_diff C)) (neutral _))
    exact same_trans (RealLinear.slope x y A) E.symm
  · intro x y t _ _ _ _ _
    apply abs_cast (zero_mul (width x y)) (self_diff A)
    exact ⟨refl _,refl _⟩

structure Term where
  offset : Nat
  coeff : Value

def eval (C A : Value) (l : List Term) (x : Value) : Value :=
  match l with
  | [] => add (mul x A) C
  | p::ps => add (mul (UnitPowerModulus.power (p.offset+2) x) p.coeff) (eval C A ps x)

def sec (A : Value) (l : List Term) (x y : Value) : Value :=
  match l with
  | [] => A
  | p::ps => add (mul (FinitePowerSecant.secant (p.offset+1) x y) p.coeff) (sec A ps x y)

def deriv (A : Value) (l : List Term) (x : Value) : Value :=
  match l with
  | [] => A
  | p::ps => add (mul (FinitePowerSecant.derivative (p.offset+1) x) p.coeff) (deriv A ps x)

def budget (l : List Term) : Int :=
  match l with
  | [] => 0
  | p::ps => PowerIntegral.coefficient p.offset * FiniteScalarModulus.major p.coeff + budget ps

theorem computed (C A : Value) (l : List Term) :
    Tilt (eval C A l) (sec A l) (deriv A l) (budget l) := by
  induction l with
  | nil => exact affine_tilt C A
  | cons p ps ih =>
    have b := FiniteScalarModulus.major_bounds p.coeff
    exact combine (scale_tilt (power_tilt p.offset) (weak b.1) b.2) ih

theorem signed_cell {P D : Value→Value} {S : Value→Value→Value} {C B : Int}
    (h : Tilt P S D C) {x y t u : Value} (hB : 0≤B) (hu : Bounded B u)
    (ax : le (atom 0) x) (yb : le y (atom 1)) (xy : lt x y) (xt : le x t) (ty : le t y) :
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
    (h : Tilt P S D C) (x y t u : Value) :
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

def Pull (P D : Value→Value) (G : Graph) : Graph :=
  fun t v=>∃ z u,G z u ∧ Same (P t) z ∧ Same v (mul (D t) u)

theorem cofinal {P D : Value→Value} {S : Value→Value→Value} {C B : Int}
    (h : Tilt P S D C) {a b : Value} (p : Enclosed a b) {G : Graph}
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
    (h : Tilt P S D C) {a b : Value} (p : Enclosed a b) {G : Graph}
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
    (h : Tilt P S D C) {a b : Value} (p : Enclosed a b) {G : Graph}
    (geo : CofinalMeshBudget.Geometry P a b) (g : Integrates G (P a) (P b))
    (d : Dense (Pull P D G) a b) :
    Integrates (Pull P D G) a b ∧ Agree (ordinary (Pull P D G) a b) (ordinary G (P a) (P b)) :=
  CofinalMeshBudget.recover geo (automatic_budget h p geo g) p.2.1
    (OrdinaryTag.supply.mpr ⟨p.2.1,d⟩) g

#print axioms automatic_budget
#print axioms rational_recover
#print axioms affine_tilt
#print axioms self_diff
#print axioms zero_mul
#print axioms neutral
#print axioms FiniteScalarModulus.major_bounds
#print axioms computed
#print axioms signed_cell
#print axioms balance
#print axioms combine
#print axioms scale_tilt
#print axioms power_tilt
end PolynomialWidth

