import ControlledBranchSubstitution0325
import HornerNonlinearPush0325
import PolynomialSecantRate0325
import PolynomialPositiveSecant0325
import PolynomialDerivativeGuard0325
import CompletedPolynomialCoordinate0325
import CubicStationaryRate0325
set_option autoImplicit false
namespace CoefficientPole.PolynomialQuotientSubstitution0325
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedContinuity (Center)
open NamedGraph (Agree)
open WindowOscillation (InWindow)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open ValueJetMeshComparison0245 (actualGraph actualValue)
open HornerNonlinearPush0325 (change secant jacobian)
open FiniteIntervalBounds (Bounded)
open FiniteQuotientModulus (horner)
open NamedQuotient (name)
open OrderFreeValueIntegral0255 (integral)
open GaugeReplay (carryLe)
open SignedOrderCore (oneRep)

def pulled (p q : Row) (l k : Nat) (cs : List Value) (x : Value) : RationalDensity.Graph :=
  NonlinearTaggedPush0305.pull (change cs) (jacobian cs) (actualGraph p q l k (change cs x))

private theorem imageBound (p q : Row) (l k : Nat) (cs : List Value) {a b c d : Value}
    {X : Family} {h P N : Int} (C : Chart p q l k c d X h P N)
    (B : ∀ x, InWindow x a b → InWindow (change cs x) c d) :
    ∃ A : Int, 0<A ∧ ∀ x t z, InWindow x a b → InWindow t a b →
      actualGraph p q l k (change cs x) (change cs t) z → Bounded A z := by
  obtain ⟨A,AP,AB⟩ := (CompletedQuotientLocal0250.control p q l k C).bound
  exact ⟨A,AP,fun x t z X0 T E =>
    let L := AB _ _ (B x X0) (B t T)
    ⟨carryLe rfl E L.1,carryLe E rfl L.2⟩⟩

theorem push (p q : Row) (l k : Nat) (cs : List Value) {a b : Value} {X : Family} {h P N : Int}
    (C : Chart p q l k (change cs a) (change cs b) X h P N)
    (B : ∀ x, InWindow x a b → InWindow (change cs x) (change cs a) (change cs b))
    (S : MonotoneMeshImage0305.Monotone (change cs) a b) :
    NonlinearJointCompletion0305.BlockPush (change cs) a b (change cs a) (change cs b)
      (pulled p q l k cs) (actualGraph p q l k) := by
  intro j J n
  obtain ⟨A,AP,AB⟩ := imageBound p q l k cs C B
  have N0 : 0<Int.ofNat n+1 := Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide)
  obtain ⟨i,I,Q⟩ := HornerNonlinearPush0325.push cs AP AB S N0 J
  obtain ⟨k0,K0⟩ := oneRep I
  change i=Int.ofNat k0+1 at K0
  exact ⟨k0,fun x u v w X0 U V H => Q _ (K0.symm ▸ Int.le_refl i) x u v w X0 U V H⟩

theorem pushReverse (p q : Row) (l k : Nat) (cs : List Value)
    {a b : Value} {X : Family} {h P N : Int}
    (C : Chart p q l k (change cs b) (change cs a) X h P N)
    (B : ∀ x, InWindow x a b → InWindow (change cs x) (change cs b) (change cs a))
    (S : NonlinearDescendingPush0315.Antitone (change cs) a b) :
    DecreasingJointCompletion0315.BlockPush (change cs) a b (change cs b) (change cs a)
      (pulled p q l k cs) (actualGraph p q l k) := by
  intro j J n
  obtain ⟨A,AP,AB⟩ := imageBound p q l k cs C B
  have N0 : 0<Int.ofNat n+1 := Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide)
  obtain ⟨i,I,Q⟩ := HornerNonlinearPush0325.pushReverse cs AP AB S N0 J
  obtain ⟨k0,K0⟩ := oneRep I
  change i=Int.ofNat k0+1 at K0
  exact ⟨k0,fun x u v w X0 U V H => Q _ (K0.symm ▸ Int.le_refl i) x u v w X0 U V H⟩

private theorem dense (p q : Row) (l k : Nat) (cs : List Value) {a b : Value} :
    ∀ x, RationalDensity.Dense (pulled p q l k cs x) a b :=
  fun x t _ _ A B C D => ⟨t,_,A,B,C,D,actualValue p q l k (change cs x) (change cs t),rfl,rfl⟩

theorem increasing (p q : Row) (l k : Nat) (cs : List Value)
    {a b : Value} {X U V Z : Family} {s P N : Int}
    (O : le a b) (R : ControlledMapOrder0305.Rate (change cs) a b)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (change cs a) (change cs b) Z s P N)
    (E : ∃ u, Upper U u ∧ Lower V u) :
    let f := change cs
    let G := ParametricMesh0230.jointRead (pulled p q l k cs) a b X U V
    Supply G ∧ Cauchy G ∧ Agree G
      (integral p q l k (f a) (f b) (name a b f X) (name a b f U) (name a b f V)) := by
  have S := PolynomialSecantRate0325.monotone R (PolynomialSecantRate0325.hornerSame cs)
  have B : ∀ x, InWindow x a b → InWindow (change cs x) (change cs a) (change cs b) :=
    fun x X0 => ⟨S a x ⟨SignedOrderCore.refl _,O⟩ X0 X0.1,
      S x b X0 ⟨O,SignedOrderCore.refl _⟩ X0.2⟩
  have X' := CompletedControlledMap0305.mapCenter O (horner cs) HX B
  exact ControlledBranchSubstitution0325.increasing p q l k O (B a ⟨SignedOrderCore.refl _,O⟩).2
    HX HU HV ⟨X',C.2⟩ B (horner cs) E R (dense p q l k cs) (push p q l k cs C B S)

theorem decreasing (p q : Row) (l k : Nat) (cs : List Value)
    {a b : Value} {X U V Z : Family} {s P N : Int}
    (O : le a b) (R : ControlledMapOrder0305.ReverseRate (change cs) a b)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (change cs b) (change cs a) Z s P N)
    (E : ∃ u, Upper U u ∧ Lower V u) :
    let f := change cs
    let G := ParametricMesh0230.jointRead (pulled p q l k cs) a b X U V
    Supply G ∧ Cauchy G ∧ Agree G
      (integral p q l k (f b) (f a) (name a b f X) (name a b f U) (name a b f V)) := by
  have S := PolynomialSecantRate0325.antitone R (PolynomialSecantRate0325.hornerSame cs)
  have B : ∀ x, InWindow x a b → InWindow (change cs x) (change cs b) (change cs a) :=
    fun x X0 => ⟨S x b X0 ⟨O,SignedOrderCore.refl _⟩ X0.2,
      S a x ⟨SignedOrderCore.refl _,O⟩ X0 X0.1⟩
  have X' := CompletedControlledMap0305.mapCenter O (horner cs) HX B
  exact ControlledDecreasingSubstitution0315.quotient p q l k O (B a ⟨SignedOrderCore.refl _,O⟩).1
    HX HU HV ⟨X',C.2⟩ E B (horner cs) R (dense p q l k cs) (pushReverse p q l k cs C B S)

theorem increasingFromDerivative (p q : Row) (l k : Nat) (cs : List Value)
    {a b : Value} {X U V Z : Family} {s P N : Int} {m : Value}
    (O : le a b) (M : 0<m.v)
    (Bound : ∀ t, InWindow t a b → le m (jacobian cs t))
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (change cs a) (change cs b) Z s P N)
    (E : ∃ u, Upper U u ∧ Lower V u) :
    let f := change cs
    let G := ParametricMesh0230.jointRead (pulled p q l k cs) a b X U V
    Supply G ∧ Cauchy G ∧ Agree G
      (integral p q l k (f a) (f b) (name a b f X) (name a b f U) (name a b f V)) :=
  increasing p q l k cs O (PolynomialSecantRate0325.polynomialRate cs
    (PolynomialDerivativeGuard0325.lowerGuard cs M Bound)) HX HU HV C E

theorem decreasingFromDerivative (p q : Row) (l k : Nat) (cs : List Value)
    {a b : Value} {X U V Z : Family} {s P N : Int} {m : Value}
    (O : le a b) (M : m.v<0)
    (Bound : ∀ t, InWindow t a b → le (jacobian cs t) m)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (change cs b) (change cs a) Z s P N)
    (E : ∃ u, Upper U u ∧ Lower V u) :
    let f := change cs
    let G := ParametricMesh0230.jointRead (pulled p q l k cs) a b X U V
    Supply G ∧ Cauchy G ∧ Agree G
      (integral p q l k (f b) (f a) (name a b f X) (name a b f U) (name a b f V)) :=
  decreasing p q l k cs O (PolynomialSecantRate0325.polynomialReverseRate cs
    (PolynomialDerivativeGuard0325.upperGuard cs M Bound)) HX HU HV C E

theorem cubicStationary :
    (jacobian CubicStationaryRate0325.coeffs (MovingWindow.atom 0)).v = 0 := by decide

/-- The cubic specialization works even when the source interval crosses
    its zero derivative at zero. The endpoint order is recovered at a
    cubic precision rate, not from a positive global derivative bound. -/
theorem cubic (p q : Row) (l k : Nat)
    {a b : Value} {X U V Z : Family} {s P N : Int}
    (O : le a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (change CubicStationaryRate0325.coeffs a)
      (change CubicStationaryRate0325.coeffs b) Z s P N)
    (E : ∃ u, Upper U u ∧ Lower V u) :
    let f := change CubicStationaryRate0325.coeffs
    let G := ParametricMesh0230.jointRead (pulled p q l k CubicStationaryRate0325.coeffs) a b X U V
    Supply G ∧ Cauchy G ∧ Agree G
      (integral p q l k (f a) (f b) (name a b f X) (name a b f U) (name a b f V)) :=
  increasing p q l k CubicStationaryRate0325.coeffs O (CubicStationaryRate0325.rate a b) HX HU HV C E

#print axioms increasing
#print axioms decreasing
#print axioms cubic
#print axioms cubicStationary
#print axioms increasingFromDerivative
#print axioms decreasingFromDerivative
end CoefficientPole.PolynomialQuotientSubstitution0325
