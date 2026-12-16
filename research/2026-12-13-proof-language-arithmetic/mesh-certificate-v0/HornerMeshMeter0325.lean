import HornerSecantMeter0325
import MixedSeamClamp0320
set_option autoImplicit false
namespace CoefficientPole.HornerMeshMeter0325
open ModulusZone (Value)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open FiniteIntervalBounds (Bounded)
open HornerNonlinearPush0325 (change jacobian secant)
open NonlinearTaggedPush0305 (pull)
open MonotoneMeshImage0305 (FineMap Monotone)
open NonlinearDescendingPush0315 (Antitone)
open FreeSeam (Block)
open OrientedCut (neg)
open FiniteModulusSum (monotone)
local notation "M" => RealLinear.mul

def cellPrecision (d t : Int) : Int := t*(d+d)+1
def cutoff (d B : Int) (A : List Value) (j t : Int) : Int :=
  max (FiniteHornerModulus.meter d A j) (HornerSecantMeter0325.meter d A (cellPrecision d t*B))

private theorem cellPositive {d t : Int} (D : 0<d) (T : 0<t) : 0<cellPrecision d t :=
  Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.le_of_lt T) (Int.le_of_lt (Int.add_pos D D))) (by decide)

private theorem comm (x y : Value) : M x y = M y x := by
  have E {a b : Value} (v : a.v=b.v) (d : a.d=b.d) : a=b := by
    cases a; cases b; cases v; cases d; rfl
  exact E (Int.mul_comm ..) (Int.mul_comm ..)

theorem controls (A : List Value) {a b : Value} {d B j t k : Int}
    (D : 0<d) (BP : 0<B) (Box : ∀ x, InWindow x a b → Bounded d x)
    (J : 0<j) (T : 0<t) (K : cutoff d B A j t ≤ k) :
    0<k ∧ 0<cellPrecision d t ∧ FineMap (change A) a b k j ∧
      ∀ x y r z, InWindow x a b → InWindow y a b → InWindow r a b →
        Near k x r → Near k y r → Bounded B z →
          Near (cellPrecision d t) (M z (jacobian A r)) (M z (secant A x y)) := by
  have E := cellPositive D T
  obtain ⟨L,LB⟩ := FiniteHornerModulus.continuity D A J
  have R := (HornerSecantMeter0325.continuity D A (Int.mul_pos E BP)).1
  have LK := Int.le_trans (Int.le_max_left ..) K
  have RK := Int.le_trans (Int.le_max_right ..) K
  refine ⟨Int.lt_of_lt_of_le L LK,E,
    fun x y X Y C => LB x y (Box x X) (Box y Y) (monotone L LK C),
    fun x y r z X Y S XR YR Z => ?_⟩
  have Q := HornerSecantMeter0325.diagonalAt D A (Int.mul_pos E BP)
    (Box x X) (Box y Y) (Box r S) (monotone R RK XR) (monotone R RK YR)
  rw [comm z (jacobian A r),comm z (secant A x y)]
  exact RateContinuity.pull E (RealLinear.slope ..) Z ⟨Q.2,Q.1⟩

theorem push (A : List Value) {a b : Value} {G : Value → Value → Prop} {d B j t k : Int}
    (D : 0<d) (BP : 0<B) (Box : ∀ x, InWindow x a b → Bounded d x)
    (Bound : ∀ r z, InWindow r a b → G (change A r) z → Bounded B z)
    (Mono : Monotone (change A) a b) (J : 0<j) (T : 0<t) (K : cutoff d B A j t ≤ k)
    {u v w : Value} (U : InWindow u a b) (V : InWindow v a b)
    (W : Block (pull (change A) (jacobian A) G) a b k u v w) :
    ∃ z, Block G (change A a) (change A b) j (change A u) (change A v) z ∧ Near t w z := by
  obtain ⟨I,E,F,Bnd⟩ := controls A D BP Box J T K
  obtain ⟨z,Z,H⟩ := NonlinearTaggedPush0305.pushBlock I J E Mono (HornerNonlinearPush0325.exact A)
    F (fun x y r z X Y S XR YR R => Bnd x y r z X Y S XR YR (Bound r z S R)) U V W
  have Big := PacketMeshExact.width_budget T (Box u U) (Box v V)
  obtain ⟨H1,H2⟩ := MixedSeamClamp0320.brackets H
  exact ⟨z,Z,⟨GaugeLedger.small T E Big H2,GaugeLedger.small T E Big H1⟩⟩

theorem pushReverse (A : List Value) {a b : Value} {G : Value → Value → Prop} {d B j t k : Int}
    (D : 0<d) (BP : 0<B) (Box : ∀ x, InWindow x a b → Bounded d x)
    (Bound : ∀ r z, InWindow r a b → G (change A r) z → Bounded B z)
    (Anti : Antitone (change A) a b) (J : 0<j) (T : 0<t) (K : cutoff d B A j t ≤ k)
    {u v w : Value} (U : InWindow u a b) (V : InWindow v a b)
    (W : Block (pull (change A) (jacobian A) G) a b k u v w) :
    ∃ z, Block G (change A b) (change A a) j (change A v) (change A u) z ∧ Near t w (neg z) := by
  obtain ⟨I,E,F,Bnd⟩ := controls A D BP Box J T K
  obtain ⟨z,Z,H⟩ := NonlinearDescendingPush0315.pushBlock I J E Anti (HornerNonlinearPush0325.exact A)
    F (fun x y r z X Y S XR YR R => Bnd x y r z X Y S XR YR (Bound r z S R)) U V W
  have Big := PacketMeshExact.width_budget T (Box u U) (Box v V)
  have NN : AdjacentSplice.Same z (neg (neg z)) := by simp only [AdjacentSplice.Same,neg,Int.neg_neg]
  have HS := GaugeReplay.carryAdd (show AdjacentSplice.Same w w from rfl) NN
  have H' : OptionalTailBudget.AbsAtMost _ (EndpointMotion.add w (neg (neg z))) :=
    ⟨GaugeReplay.carryLe HS rfl H.1,
      GaugeReplay.carryLe (WindowPacket.neg_same HS) rfl H.2⟩
  obtain ⟨H1,H2⟩ := MixedSeamClamp0320.brackets H'
  exact ⟨z,Z,⟨GaugeLedger.small T E Big H2,GaugeLedger.small T E Big H1⟩⟩

#print axioms controls
#print axioms push
#print axioms pushReverse
end CoefficientPole.HornerMeshMeter0325
