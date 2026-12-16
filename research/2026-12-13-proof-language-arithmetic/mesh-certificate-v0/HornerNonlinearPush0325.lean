import FiniteTaylorJetFTC0230
import UniformNonlinearPush0305
import UniformDescendingPush0315
set_option autoImplicit false
namespace CoefficientPole.HornerNonlinearPush0325
open ModulusZone (Value)
open MovingWindow (Near)
open AdjacentSplice (Same)
open WindowOscillation (InWindow)
open FiniteIntervalBounds (Bounded)
open NonlinearTaggedPush0305 (Exact pull)
open MonotoneMeshImage0305 (FineMap Monotone)
open NonlinearDescendingPush0315 (Antitone)
open FreeSeam (Block)
open OrientedCut (neg)
local notation "M" => RealLinear.mul

def change (A : List Value) (x : Value) : Value := FiniteHornerModulus.eval x A
def secant (A : List Value) (x y : Value) : Value := FiniteHornerSecant.secant x y A
def jacobian (A : List Value) (x : Value) : Value := FiniteHornerModulus.eval x (FiniteHornerDerivative.derivative A)

theorem exact (A : List Value) : Exact (change A) (secant A) :=
  fun x y => FiniteHornerSecant.exact_change x y A

theorem fine (A : List Value) (a b : Value) (j : Int) (J : 0<j) :
    ∃ i : Int, 0<i ∧ FineMap (change A) a b i j := by
  obtain ⟨M',H,B⟩ := CubicTiltFTC.major a b
  exact ⟨_, (FiniteHornerModulus.continuity H A J).1,
    fun x y X Y Hxy => (FiniteHornerModulus.continuity H A J).2 x y (B x X) (B y Y) Hxy⟩

theorem secantControl (A : List Value) (a b : Value) :
    NamedTernaryPolynomial0215.Control (fun x y _ => secant A x y) a b := by
  exact TernarySecantControl0215.secantControl
    (FiniteTaylorJetFTC0230.constantList A)
    NamedTernaryPolynomial0215.first NamedTernaryPolynomial0215.second

theorem nearJacobian (A : List Value) {a b : Value} {j : Int} (J : 0<j) :
    ∃ i : Int, 0<i ∧ ∀ x y t,
      InWindow x a b → InWindow y a b → InWindow t a b →
      Near i x t → Near i y t → Near j (secant A x y) (jacobian A t) := by
  obtain ⟨i,I,H⟩ := (secantControl A a b).near j J
  refine ⟨i,I,fun x y t X Y T HX HY => ?_⟩
  have E := H x y t t t t X Y T T T T HX HY (CanonicalSecant.same_near I rfl)
  have D := FiniteHornerDerivative.diagonal t A
  exact ⟨fun bad => E.1 (GaugeReplay.carrySep rfl D.symm bad),
    fun bad => E.2 (GaugeReplay.carrySep D.symm rfl bad)⟩

private theorem comm (x y : Value) : M x y = M y x := by
  have E {a b : Value} (v : a.v=b.v) (d : a.d=b.d) : a=b := by
    cases a; cases b; cases v; cases d; rfl
  exact E (Int.mul_comm ..) (Int.mul_comm ..)

theorem localError (A : List Value) {a b : Value} {G : Value → Value → Value → Prop}
    {B : Int} (BP : 0<B)
    (Bound : ∀ p t z, InWindow p a b → InWindow t a b →
      G p (change A t) z → Bounded B z) (e : Int) (E : 0<e) :
    ∃ i : Int, 0<i ∧ ∀ p x y t z, InWindow p a b →
      InWindow x a b → InWindow y a b → InWindow t a b →
      Near i x t → Near i y t → G p (change A t) z →
        Near e (M z (jacobian A t)) (M z (secant A x y)) := by
  obtain ⟨i,I,H⟩ := nearJacobian A (a:=a) (b:=b) (Int.mul_pos E BP)
  refine ⟨i,I,fun p x y t z P X Y T HX HY Gt => ?_⟩
  rw [comm z (jacobian A t),comm z (secant A x y)]
  have R := H x y t X Y T HX HY
  exact RateContinuity.pull E (RealLinear.slope ..) (Bound p t z P T Gt) ⟨R.2,R.1⟩

theorem push (A : List Value) {a b : Value} {G : Value → Value → Value → Prop}
    {B : Int} (BP : 0<B)
    (Bound : ∀ p t z, InWindow p a b → InWindow t a b →
      G p (change A t) z → Bounded B z)
    (Mono : Monotone (change A) a b) {j t : Int} (J : 0<j) (T : 0<t) :
    ∃ i : Int, 0<i ∧ ∀ k, i≤k → ∀ p u v w, InWindow p a b →
      InWindow u a b → InWindow v a b → Block (pull (change A) (jacobian A) (G p)) a b k u v w →
        ∃ z, Block (G p) (change A a) (change A b) j (change A u) (change A v) z ∧ Near t w z :=
  UniformNonlinearPush0305.push Mono (exact A) (fine A a b) (localError A BP Bound) J T

theorem pushReverse (A : List Value) {a b : Value} {G : Value → Value → Value → Prop}
    {B : Int} (BP : 0<B)
    (Bound : ∀ p t z, InWindow p a b → InWindow t a b →
      G p (change A t) z → Bounded B z)
    (Anti : Antitone (change A) a b) {j t : Int} (J : 0<j) (T : 0<t) :
    ∃ i : Int, 0<i ∧ ∀ k, i≤k → ∀ p u v w, InWindow p a b →
      InWindow u a b → InWindow v a b → Block (pull (change A) (jacobian A) (G p)) a b k u v w →
        ∃ z, Block (G p) (change A b) (change A a) j (change A v) (change A u) z ∧ Near t w (neg z) :=
  UniformDescendingPush0315.push Anti (exact A) (fine A a b) (localError A BP Bound) J T

#print axioms exact
#print axioms fine
#print axioms secantControl
#print axioms nearJacobian
#print axioms localError
#print axioms push
#print axioms pushReverse
end CoefficientPole.HornerNonlinearPush0325
