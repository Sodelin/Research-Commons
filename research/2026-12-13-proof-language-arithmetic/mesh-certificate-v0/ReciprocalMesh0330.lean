import ReciprocalOrder0330
import ChartLocalSecant0330
import UniformDescendingPush0315
set_option autoImplicit false
namespace CoefficientPole.ReciprocalMesh0330
open ModulusZone (Value)
open WindowSlope (area)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open AdjacentSplice (Same)
open RationalProgram (inv)
open EndpointMotion (add)
open OrientedCut (neg)
open FiniteIntervalBounds (Bounded)
open ReciprocalOrder0330 (guard pointPositive invPos)
open NonlinearTaggedPush0305 (pull)
open FreeSeam (Block)
local notation "M" => RealLinear.mul

def slope (x y : Value) : Value := neg (M (inv x) (inv y))
def jacobian (x : Value) : Value := slope x x

theorem localExact {a b : Value} (A : 0<a.v) : ChartLocalSecant0330.LocalExact a b inv slope := by
  intro x y X Y
  simp only [slope,invPos (pointPositive A X.1),invPos (pointPositive A Y.1),
    Same,area,AdjacentSplice.delta,add,AdjacentSplice.plus,neg,RealLinear.mul,
    Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,Int.mul_neg,Int.neg_mul,Int.neg_sub,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  exact Int.sub_eq_add_neg

theorem exact {a b : Value} (A : 0<a.v) :
    NonlinearTaggedPush0305.Exact inv (ChartLocalSecant0330.extend a b inv slope) :=
  ChartLocalSecant0330.exact (localExact A) WindowPacket.inv_same

theorem inverseJacobian {x : Value} (X : 0<x.v) :
    Same (M (jacobian (inv x)) (jacobian x)) (MovingWindow.atom 1) := by
  rw [jacobian,slope,jacobian,slope,ReciprocalOrder0330.involution X,invPos X]
  simp only [Same,RealLinear.mul,neg,MovingWindow.atom,Int.mul_neg,Int.neg_mul,
    Int.neg_neg,Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]

theorem localError {a b : Value} (A : 0<a.v) {j : Int} (J : 0<j)
    {x y t : Value} (X : InWindow x a b) (Y : InWindow y a b) (T : InWindow t a b)
    (HX : Near ((((2*j)*a.d))*(a.d*a.d)) x t)
    (HY : Near ((((2*j)*a.d))*(a.d*a.d)) y t) :
    Near j (slope x y) (jacobian t) := by
  have L := RationalProgram.inv_near a.pos (guard A X) (guard A T) HX
  have R := RationalProgram.inv_near a.pos (guard A Y) (guard A T) HY
  have P := FiniteProductModulus.bounded_product_near J (RationalProgram.inv_box a.pos (guard A T))
    (RationalProgram.inv_box a.pos (guard A Y)) L R
  exact ⟨fun E => P.2 (OrientedCut.reflected.mp E),fun E => P.1 (OrientedCut.reflected.mp E)⟩

private theorem comm (x y : Value) : M x y = M y x := by
  have E {a b : Value} (v : a.v=b.v) (d : a.d=b.d) : a=b := by
    cases a; cases b; cases v; cases d; rfl
  exact E (Int.mul_comm ..) (Int.mul_comm ..)

theorem push {a b : Value} (A : 0<a.v) {G : Value → Value → Value → Prop} {B : Int}
    (BP : 0<B)
    (Bound : ∀ p t z, InWindow p a b → InWindow t a b → G p (inv t) z → Bounded B z)
    {j t : Int} (J : 0<j) (T : 0<t) :
    ∃ i : Int, 0<i ∧ ∀ k, i≤k → ∀ p u v w, InWindow p a b → InWindow u a b →
      InWindow v a b → Block (pull inv jacobian (G p)) a b k u v w →
      ∃ z, Block (G p) (inv b) (inv a) j (inv v) (inv u) z ∧ Near t w (neg z) := by
  refine UniformDescendingPush0315.push (D:=jacobian) (G:=G) (ReciprocalOrder0330.antitone A) (exact (b:=b) A) (ReciprocalOrder0330.fine A) ?_ J T
  intro e E
  have P := Int.mul_pos E BP
  have AP := Int.mul_pos a.pos a.pos
  refine ⟨_,Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide : (0:Int)<2) P) a.pos) AP,
    fun p x y t z PW X Y TW HX HY H => ?_⟩
  rw [ChartLocalSecant0330.onChart X Y,comm z (jacobian t),comm z (slope x y)]
  have R := localError A P X Y TW HX HY
  exact RateContinuity.pull E (RealLinear.slope ..) (Bound p t z PW TW H) ⟨R.2,R.1⟩

#print axioms localExact
#print axioms exact
#print axioms inverseJacobian
#print axioms localError
#print axioms push
end CoefficientPole.ReciprocalMesh0330
