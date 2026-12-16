import RationalCoordinateDerivativeGuard0330
import ChartLocalSecant0330
import ReciprocalOrder0330
set_option autoImplicit false
namespace CoefficientPole.RationalCoordinateSubstitution0330
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedContinuity (Center)
open NamedGraph (Agree)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open RationalCoordinate0330 (Guard slope)
open HornerQuotientSecant0200 (value)
open ControlledMapOrder0305 (Rate ReverseRate)
open NamedQuotient (name)
open OrderFreeValueIntegral0255 (integral)
open RationalProgram (inv)
open OrientedCut (neg)
open AdjacentSplice (Same)
open FiniteQuotientModulus (Control)
open SignedOrderCore (mulPos)
local notation "M" => RealLinear.mul

theorem increasing (p q : Row) (l k : Nat) (A B : List Value) {a b : Value}
    {X U V Z : Family} {h P N : Int}
    (O : le a b) (G : RationalCoordinate0330.Guard B a b) (R : Rate (value A B) a b)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (value A B a) (value A B b) Z h P N) (E : ∃ t, Upper U t ∧ Lower V t) :
    let f := value A B
    let F := ParametricMesh0230.jointRead (ControlledSecantMesh0325.pulled p q l k f (slope A B)) a b X U V
    Supply F ∧ Cauchy F ∧ Agree F
      (integral p q l k (f a) (f b) (name a b f X) (name a b f U) (name a b f V)) :=
  ControlledSecantSubstitution0325.increasing p q l k O (RationalCoordinate0330.valueControl A B G)
    (RationalCoordinate0330.control A B G) (RationalCoordinate0330.exact A B)
    (RationalCoordinate0330.valueSame A B) R HX HU HV C E

theorem decreasing (p q : Row) (l k : Nat) (A B : List Value) {a b : Value}
    {X U V Z : Family} {h P N : Int}
    (O : le a b) (G : RationalCoordinate0330.Guard B a b) (R : ReverseRate (value A B) a b)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (value A B b) (value A B a) Z h P N) (E : ∃ t, Upper U t ∧ Lower V t) :
    let f := value A B
    let F := ParametricMesh0230.jointRead (ControlledSecantMesh0325.pulled p q l k f (slope A B)) a b X U V
    Supply F ∧ Cauchy F ∧ Agree F
      (integral p q l k (f b) (f a) (name a b f X) (name a b f U) (name a b f V)) :=
  ControlledSecantSubstitution0325.decreasing p q l k O (RationalCoordinate0330.valueControl A B G)
    (RationalCoordinate0330.control A B G) (RationalCoordinate0330.exact A B)
    (RationalCoordinate0330.valueSame A B) R HX HU HV C E

theorem increasingFromDerivative (p q : Row) (l k : Nat) (A B : List Value) {a b : Value}
    {X U V Z : Family} {h P N : Int} {m : Value}
    (O : le a b) (G : RationalCoordinate0330.Guard B a b) (MP : 0<m.v)
    (D : ∀ t, InWindow t a b → le m (RationalCoordinate0330.jacobian A B t))
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (value A B a) (value A B b) Z h P N) (E : ∃ t, Upper U t ∧ Lower V t) :
    let f := value A B
    let F := ParametricMesh0230.jointRead (ControlledSecantMesh0325.pulled p q l k f (slope A B)) a b X U V
    Supply F ∧ Cauchy F ∧ Agree F
      (integral p q l k (f a) (f b) (name a b f X) (name a b f U) (name a b f V)) :=
  increasing p q l k A B O G (PolynomialSecantRate0325.rate (RationalCoordinate0330.exact A B)
    (RationalCoordinateDerivativeGuard0330.lowerGuard A B G MP D)) HX HU HV C E

theorem decreasingFromDerivative (p q : Row) (l k : Nat) (A B : List Value) {a b : Value}
    {X U V Z : Family} {h P N : Int} {m : Value}
    (O : le a b) (G : RationalCoordinate0330.Guard B a b) (MP : m.v<0)
    (D : ∀ t, InWindow t a b → le (RationalCoordinate0330.jacobian A B t) m)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (value A B b) (value A B a) Z h P N) (E : ∃ t, Upper U t ∧ Lower V t) :
    let f := value A B
    let F := ParametricMesh0230.jointRead (ControlledSecantMesh0325.pulled p q l k f (slope A B)) a b X U V
    Supply F ∧ Cauchy F ∧ Agree F
      (integral p q l k (f b) (f a) (name a b f X) (name a b f U) (name a b f V)) :=
  decreasing p q l k A B O G (PolynomialSecantRate0325.reverseRate (RationalCoordinate0330.exact A B)
    (RationalCoordinateDerivativeGuard0330.upperGuard A B G MP D)) HX HU HV C E

def reciprocalSecant (x y : Value) : Value := neg (inv (M x y))

theorem reciprocalExact {a b : Value} (A : 0<a.v) :
    ChartLocalSecant0330.LocalExact a b inv reciprocalSecant := by
  intro x y X Y
  have XP := ReciprocalOrder0330.pointPositive A X.1
  have YP := ReciprocalOrder0330.pointPositive A Y.1
  have KP : 0<(M x y).v := mulPos XP YP
  unfold reciprocalSecant
  rw [ReciprocalOrder0330.invPos KP,ReciprocalOrder0330.invPos XP,ReciprocalOrder0330.invPos YP]
  simp only [Same,area,AdjacentSplice.delta,RealLinear.mul,EndpointMotion.add,AdjacentSplice.plus,
    neg,Int.neg_mul,Int.mul_neg,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem reciprocalControl {a b : Value} (A : 0<a.v) : Control reciprocalSecant a b := by
  obtain ⟨B,BP,BW⟩ := CubicTiltFTC.major a b
  have I : Control (fun x (_ : Value) => x) a b :=
    ⟨⟨B,BP,fun x _ X _ => BW x X⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ P _ => P⟩⟩
  exact (CompletedQuotientLocal0250.reciprocal (I.product I.flip) (mulPos a.pos a.pos)
    (fun x y X Y => SquarefreeGuardTransfer.away_product a.pos a.pos
      (ReciprocalOrder0330.guard A X) (ReciprocalOrder0330.guard A Y))).reflect

/-- A genuine rational, nonpolynomial change: x ↦ 1/x on a positive
    source window. Its pole is excluded by the one endpoint sign. -/
theorem reciprocal (p q : Row) (l k : Nat) {a b : Value}
    {X U V Z : Family} {h P N : Int}
    (O : le a b) (A : 0<a.v) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (inv b) (inv a) Z h P N) (E : ∃ t, Upper U t ∧ Lower V t) :
    let F := ParametricMesh0230.jointRead (ControlledSecantMesh0325.pulled p q l k inv reciprocalSecant) a b X U V
    Supply F ∧ Cauchy F ∧ Agree F
      (integral p q l k (inv b) (inv a) (name a b inv X) (name a b inv U) (name a b inv V)) :=
  ChartLocalSecant0330.decreasing p q l k O (ReciprocalOrder0330.control A) (reciprocalControl A)
    (reciprocalExact A) WindowPacket.inv_same (ReciprocalOrder0330.reverseRate A O) HX HU HV C E

#print axioms increasing
#print axioms decreasing
#print axioms increasingFromDerivative
#print axioms decreasingFromDerivative
#print axioms reciprocalExact
#print axioms reciprocalControl
#print axioms reciprocal
end CoefficientPole.RationalCoordinateSubstitution0330
