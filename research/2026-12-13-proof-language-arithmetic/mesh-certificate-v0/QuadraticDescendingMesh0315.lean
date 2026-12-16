import QuadraticReverseRate0305
import NonlinearDescendingPush0315
set_option autoImplicit false
namespace CoefficientPole.QuadraticDescendingMesh0315
open ModulusZone (Value)
open WindowSlope (area)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open SignedOrderCore (positive mulPos)
open QuadraticChange0305 (change secant jacobian)
open FiniteIntervalBounds (Bounded)
open GaugeLedger (unit)
open OptionalTailBudget (AbsAtMost)
open EndpointMotion (add)
open OrientedCut (neg)
open NonlinearTaggedPush0305 (pull)
open FreeSeam (Block)
local notation "M" => RealLinear.mul

def NegativeGuard (s c a b : Value) : Prop :=
  (0≤c.v ∧ (jacobian s c b).v<0) ∨ (c.v≤0 ∧ (jacobian s c a).v<0)

theorem antitone (r s c : Value) {a b : Value} (S : NegativeGuard s c a b) :
    NonlinearDescendingPush0315.Antitone (change r s c) a b := by
  intro x y X Y L
  by_cases D : CutAudit.lt x y
  · exact Int.le_of_lt (QuadraticChangeWindow0305.reverse r s c S x y X Y D)
  · have E : AdjacentSplice.Same x y := Int.le_antisymm L (Int.le_of_not_gt D)
    exact GaugeReplay.carryLe (QuadraticChangeWindow0305.same r s c E) rfl (Int.le_refl _)

theorem nearWeight (r s c : Value) {a b : Value} {G : Value → Value → Prop} {A e : Int}
    (E : 0<e) (A0 : 0<A)
    (B : ∀ t z, InWindow t a b → G (change r s c t) z → Bounded A z) :
    ∃ i : Int, 0<i ∧ ∀ x y t z, InWindow x a b → InWindow y a b → InWindow t a b →
      Near i x t → Near i y t → G (change r s c t) z →
      Near e (M z (jacobian s c t)) (M z (secant s c x y)) := by
  obtain ⟨C0,CB⟩ := FiniteScalarModulus.major_bounds c
  refine ⟨_,mulPos (mulPos (positive 1) (mulPos E A0)) C0,fun x y t z _ _ TT XT YT GZ => ?_⟩
  have H := QuadraticChange0305.nearJacobian (s:=s) CB (mulPos E A0) XT YT
  have R := RateContinuity.pull E (RealLinear.slope _ _ z) (B t z TT GZ) H
  have K (u v : Value) : AdjacentSplice.Same (M u v) (M v u) := by
    simp only [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm]
  exact ⟨fun E => R.2 (GaugeReplay.carrySep (K ..) (K ..) E),
    fun E => R.1 (GaugeReplay.carrySep (K ..) (K ..) E)⟩

theorem block (r s c : Value) {a b : Value} {G : Value → Value → Prop} {A j e : Int}
    (J : 0<j) (E : 0<e) (A0 : 0<A) (S : NegativeGuard s c a b)
    (B : ∀ t z, InWindow t a b → G (change r s c t) z → Bounded A z) :
    ∃ i : Int, 0<i ∧ ∀ u v w, InWindow u a b → InWindow v a b →
      Block (pull (change r s c) (jacobian s c) G) a b i u v w →
      ∃ z, Block G (change r s c b) (change r s c a) j (change r s c v) (change r s c u) z ∧
        AbsAtMost (area u v (unit E)) (add w z) := by
  obtain ⟨L,LP,F⟩ := QuadraticChange0305.windowLip r s c a b
  obtain ⟨k,K,W⟩ := nearWeight r s c E A0 B
  let i := max (j*L) k
  have JL := mulPos J LP
  have I : 0<i := Int.lt_of_lt_of_le JL (Int.le_max_left ..)
  refine ⟨i,I,fun u v w U V T => ?_⟩
  exact NonlinearDescendingPush0315.pushBlock I J E
    (antitone r s c S) (QuadraticChange0305.exact r s c)
    (fun x y X Y H => F j J x y X Y (FiniteModulusSum.monotone JL (Int.le_max_left ..) H))
    (fun x y t z X Y TT XT YT GZ => W x y t z X Y TT
      (FiniteModulusSum.monotone K (Int.le_max_right ..) XT)
      (FiniteModulusSum.monotone K (Int.le_max_right ..) YT) GZ) U V T

theorem push (r s c : Value) {a b : Value} {G : Value → Value → Prop} {A j t : Int}
    (J : 0<j) (T : 0<t) (A0 : 0<A) (S : NegativeGuard s c a b)
    (B : ∀ t z, InWindow t a b → G (change r s c t) z → Bounded A z) :
    ∃ i : Int, 0<i ∧ ∀ k, i≤k → ∀ u v w, InWindow u a b → InWindow v a b →
      Block (pull (change r s c) (jacobian s c) G) a b k u v w →
      ∃ z, Block G (change r s c b) (change r s c a) j (change r s c v) (change r s c u) z ∧
        Near t w (neg z) := by
  obtain ⟨L,LP,F⟩ := QuadraticChange0305.windowLip r s c a b
  exact NonlinearDescendingPush0315.push (antitone r s c S) (QuadraticChange0305.exact r s c)
    (fun j J => ⟨j*L,mulPos J LP,F j J⟩) (fun e E => nearWeight r s c E A0 B) J T

#print axioms antitone
#print axioms nearWeight
#print axioms block
#print axioms push
end CoefficientPole.QuadraticDescendingMesh0315
