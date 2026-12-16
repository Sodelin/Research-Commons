import PolynomialSecantRate0325
set_option autoImplicit false
namespace CoefficientPole.PolynomialPositiveSecant0325
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open MovingWindow (atom)
open EndpointMotion (add)
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open PolynomialSecantRate0325 (LowerGuard)
local notation "M" => RealLinear.mul

def Nonnegative (cs : List Value) : Prop := ∀ c, c∈cs → 0≤c.v

private theorem tl {b : Value} {cs : List Value} (C : Nonnegative (b::cs)) : Nonnegative cs :=
  fun c H => C c (List.mem_cons_of_mem b H)

private theorem addNonnegative {x y : Value} (X : 0≤x.v) (Y : 0≤y.v) : 0≤(add x y).v :=
  Int.add_nonneg (Int.mul_nonneg X (Int.le_of_lt y.pos)) (Int.mul_nonneg Y (Int.le_of_lt x.pos))

private theorem mulLe {x y z : Value} (X : le x y) (Z : 0≤z.v) :
    le (M x z) (M y z) := by
  have H := Int.mul_le_mul_of_nonneg_right X (Int.mul_nonneg Z (Int.le_of_lt z.pos))
  simpa only [le,RealLinear.mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using H

private theorem mulComm (x y : Value) : AdjacentSplice.Same (M x y) (M y x) := by
  simp only [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm]

private theorem product {x y u v : Value} (X : le x y) (U : le u v)
    (PN : 0≤u.v) (QN : 0≤y.v) : le (M x u) (M y v) :=
  Spike.Stack.transV (mulLe X PN)
    (GaugeReplay.carryLe (mulComm u y) (mulComm v y) (mulLe U QN))

private theorem sum {x y u v : Value} (X : le x y) (U : le u v) : le (add x u) (add y v) := by
  have H := Spike.Stack.monotone u X
  rw [Spike.Stack.symV u x,Spike.Stack.symV u y] at H
  exact Spike.Stack.transV H (Spike.Stack.monotone y U)

theorem evalNonnegative {x : Value} (X : 0≤x.v) {cs : List Value} (C : Nonnegative cs) :
    0≤(eval x cs).v := by
  induction cs with
  | nil => exact (Int.le_refl 0)
  | cons h t I =>
    have H := Int.mul_nonneg X (I (tl C))
    exact addNonnegative H (C h (List.mem_cons_self ..))

theorem secantNonnegative {x y : Value} (X : 0≤x.v) (Y : 0≤y.v)
    {cs : List Value} (C : Nonnegative cs.tail) : 0≤(secant x y cs).v := by
  induction cs with
  | nil => exact (Int.le_refl 0)
  | cons h t I =>
    cases t with
    | nil => exact addNonnegative (Int.le_refl 0) (Int.mul_nonneg Y (I (by simp [Nonnegative])))
    | cons k q =>
      exact addNonnegative (evalNonnegative X C) (Int.mul_nonneg Y (I (tl C)))

theorem evalOrder {x y : Value} (X : 0≤x.v) (Y : 0≤y.v) (XY : le x y)
    {cs : List Value} (C : Nonnegative cs.tail) : le (eval x cs) (eval y cs) := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons h t I =>
    have V : Nonnegative t.tail := by
      cases t with
      | nil => simp [Nonnegative]
      | cons _ _ => exact tl C
    have H := product XY (I V) (evalNonnegative X C) Y
    rw [show eval x (h::t)=add (M x (eval x t)) h from rfl,
      show eval y (h::t)=add (M y (eval y t)) h from rfl,
      Spike.Stack.symV _ h,Spike.Stack.symV _ h]
    exact Spike.Stack.monotone h H

theorem secantOrder {x y u v : Value} (X : 0≤x.v) (Y : 0≤y.v) (U : 0≤u.v) (V : 0≤v.v)
    (XY : le x u) (UV : le y v) {cs : List Value} (C : Nonnegative cs.tail) :
    le (secant x y cs) (secant u v cs) := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons h t I =>
    have H : Nonnegative t.tail := by
      cases t with
      | nil => simp [Nonnegative]
      | cons _ _ => exact tl C
    exact sum (evalOrder X U XY H) (product UV (I H) (secantNonnegative X Y H) V)

private theorem nonnegativeFrom {a x : Value} (A : 0≤a.v) (X : le a x) : 0≤x.v := by
  have H := Int.le_trans (Int.mul_nonneg A (Int.le_of_lt x.pos)) X
  exact Int.le_of_not_gt (fun T => Int.not_le_of_gt (Int.mul_neg_of_neg_of_pos T a.pos) H)

/-- The constant coefficient can be arbitrary. On a nonnegative source window,
    the two-point secant is at least the derivative at the left endpoint. -/
theorem guard (cs : List Value) {a b : Value} (A : 0≤a.v)
    (C : Nonnegative cs.tail) (D : 0<(secant a a cs).v) :
    LowerGuard (fun x y => secant x y cs) a b :=
  ⟨secant a a cs,D,fun _ _ X Y =>
    secantOrder A A (nonnegativeFrom A X.1) (nonnegativeFrom A Y.1) X.1 Y.1 C⟩

theorem linearGuard (b0 b1 : Value) (tail : List Value) {a b : Value} (A : 0≤a.v)
    (C : Nonnegative tail) (B : 0<b1.v) :
    LowerGuard (fun x y => secant x y (b0::b1::tail)) a b := by
  have H : Nonnegative (b1::tail) := by
    intro t T
    rcases List.mem_cons.mp T with Z|Z
    · exact Z.symm ▸ Int.le_of_lt B
    · exact C t Z
  have P : 0<(eval a (b1::tail)).v := by
    change 0<(M a (eval a tail)).v*b1.d+b1.v*(M a (eval a tail)).d
    exact Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (Int.mul_nonneg A (evalNonnegative A C))
      (Int.le_of_lt b1.pos)) (Int.mul_pos B (M a (eval a tail)).pos)
  have V : 0≤(secant a a (b1::tail)).v := secantNonnegative A A C
  have D : 0<(secant a a (b0::b1::tail)).v :=
    Int.add_pos_of_pos_of_nonneg (Int.mul_pos P (M a (secant a a (b1::tail))).pos)
      (Int.mul_nonneg (Int.mul_nonneg A V) (Int.le_of_lt (eval a (b1::tail)).pos))
  exact guard _ A H D

#print axioms evalNonnegative
#print axioms secantNonnegative
#print axioms secantOrder
#print axioms guard
#print axioms linearGuard
end CoefficientPole.PolynomialPositiveSecant0325
