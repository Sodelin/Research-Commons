import ScalarExpAll0445
import ODEUniformUniqueness0440
import UniformStockManagement0440
set_option autoImplicit false

namespace CoefficientPole.ScalarODEUniqueness0450
open ModulusZone (Value)
open CutHost (Point less rat sub)
open RealGrid (guess)
open NamedGraph (Agree)
open MovingWindow (atom)
open RelationalTail (Family)
open OrientedCut (neg reverse)
open ExpUniform0420 (HeightWindow)
open ExpReflectedDerivative0435 (reflect reflectName)
open ProductPoint0405 (point samples)
open ScalarExpODE0445 (solution phase)
open CompletedExpCut0400 (exp)
open GenericUniformFTC0430 (UniformDerivative)
open UniformProductRule0440 (OnBound GraphBound UniformContinuous)
open ODEUniformUniqueness0440 (pointComm sumProductZero)
open IntegratingFactor0435 (productCongr productReady eqOfAgree associate oneLeft)
open RateGate (Ready)
open ZeroDerivativeUniform0430 (zeroGraph)
local notation "prod" => RealLinear.product

def factor (K T : Point) : Point := solution (reflect K) T
def equation (K : Point) (F : Point → Point) (T V : Point) : Prop := V = point K (F T)

private theorem negMul (a b : Value) : RealLinear.mul (neg a) b = neg (RealLinear.mul a b) := by
  simp only [RealLinear.mul,neg,Int.neg_mul]

/-- An actual completed product reflects in either one factor. Both
    represented products allow independent samples, related cofinally. -/
theorem reflectMul (K T : Point) : point (reflect K) T = reflect (point K T) := by
  have RK := RealGrid.ready K
  have RT := RealGrid.ready T
  have RN := RealGrid.ready (reflect K)
  have NR : Ready (reverse (guess K)) :=
    ⟨OrientedCut.supply RK.1,OrientedCut.cauchy RK.2⟩
  have RKQ := productReady RK RT
  have RNQ := productReady NR RT
  have C : Agree (prod (reverse (guess K)) (guess T)) (reverse (samples K T)) := by
    apply CofinalSameAgreement0215.agree RNQ.2 (OrientedCut.cauchy RKQ.2)
    intro n
    obtain ⟨k,K0⟩ := RK.1 n
    obtain ⟨t,T0⟩ := RT.1 n
    exact ⟨_,_,(RealLinear.center _ _).pack n (neg k) t (OrientedCut.late.mpr ⟨k,K0,rfl⟩) T0,
      OrientedCut.late.mpr ⟨_,ProductPoint0405.fromCoordinates K0 T0,rfl⟩,
      by rw [negMul]; rfl⟩
  have L := ProductPoint0405.nameAgree (reflect K) T
  have A := reflectName K
  have B := productCongr RN RT NR RT ⟨A.2,A.1⟩ ⟨RT.2,RT.2⟩
  have D := OrientedCompletedIncrement0225.reverseAgree (ProductPoint0405.nameAgree K T)
  apply eqOfAgree
  exact NamedGraph.trans (ProductPoint0405.ready (reflect K) T).1 ⟨L.2,L.1⟩
    (NamedGraph.trans RNQ.1 B (NamedGraph.trans (OrientedCut.supply RKQ.1) C
      (NamedGraph.trans (OrientedCut.supply (RealGrid.supply (point K T))) D (reflectName (point K T)))))

theorem factorEq (K T : Point) : factor K T = exp (reflect (phase K T)) := by
  unfold factor solution phase
  rw [reflectMul]

theorem cancel (K A B : Point) :
    ExponentialProduct0405.addPoint (point (point K B) A) (point B (point (reflect K) A)) =
      rat (atom 0) := by
  have X : point (point K B) A = point (point B A) K := by
    rw [associate,pointComm K (point B A)]
  have Y : point B (point (reflect K) A) = point (point B A) (reflect K) := by
    rw [pointComm (reflect K) A,←associate]
  rw [X,Y]
  exact sumProductZero K (point B A)

theorem factorContinuous (K : Point) (l u : Value) : UniformContinuous (factor K) l u := by
  obtain ⟨a,b,W⟩ := ScalarExpODE0445.phaseChart (reflect K) l u
  intro j J
  obtain ⟨m,M,E⟩ := ExpUniformStocks0440.metricExp a b j J
  obtain ⟨k,K0,C⟩ := ScalarExpODE0445.phaseContinuous (reflect K) l u m M
  exact ⟨k,K0,fun A B HA HB N => E _ _ (W A HA) (W B HB) (C A B HA HB N)⟩

theorem factorBound (K : Point) (l u : Value) : ∃ M : Int, 0<M ∧ OnBound M (factor K) l u := by
  obtain ⟨a,b,W⟩ := ScalarExpODE0445.phaseChart (reflect K) l u
  obtain ⟨M,MP,E⟩ := ExpUniformStocks0440.exponential a b
  exact ⟨M,MP,fun T HT => E _ (W T HT)⟩

/-- Conditional uniform IVP uniqueness. Only stocks for the two input
    primitives and their derivative ordinates, and continuity for F,
    are retained; the factor continuity and both derivative laws are
    already established for all completed K. -/
theorem productZero {K : Point} {F : Point → Point} {l u : Value} {M : Int}
    (MP : 0<M) (F0 : OnBound M F l u) (FA : OnBound M (factor K) l u)
    (DF : GraphBound M (equation K F) l u)
    (DA : GraphBound M (ScalarExpODE0445.law (reflect K)) l u)
    (FC : UniformContinuous F l u) (D : UniformDerivative (equation K F) F l u) :
    UniformDerivative zeroGraph (fun T => point (factor K T) (F T)) l u := by
  have E := UniformProductRule0440.uniform MP F0 FA DF DA FC (factorContinuous K l u) D
    (ScalarExpAll0445.uniform (reflect K) l u)
  intro j J
  obtain ⟨m,M,E⟩ := E j J
  refine ⟨m,M,fun T A B V HT HA HB AB Z CA CB => ?_⟩
  change V=rat (atom 0) at Z
  have G : UniformProductRule0440.graph (equation K F) (ScalarExpODE0445.law (reflect K))
    F (factor K) T V :=
    ⟨point K (F T),point (reflect K) (factor K T),rfl,rfl,Z.trans (cancel K (factor K T) (F T)).symm⟩
  have C := E T A B V HT HA HB AB G CA CB
  have Q : UniformProductRule0440.primitive F (factor K) = fun T => point (factor K T) (F T) :=
    funext (fun T => pointComm (F T) (factor K T))
  rwa [Q] at C

theorem flow {K : Point} {F : Point → Point} {l u : Value} {M : Int} {X Y : Point}
    (MP : 0<M) (F0 : OnBound M F l u) (FA : OnBound M (factor K) l u)
    (DF : GraphBound M (equation K F) l u)
    (DA : GraphBound M (ScalarExpODE0445.law (reflect K)) l u)
    (FC : UniformContinuous F l u) (D : UniformDerivative (equation K F) F l u)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y) :
    F Y = point (exp (sub (phase K Y) (phase K X))) (F X) := by
  have H := productZero MP F0 FA DF DA FC D
  have E : (fun T => point (factor K T) (F T)) =
      (fun T => point (exp (reflect (phase K T))) (F T)) :=
    funext (fun T => congrArg (fun v => point v (F T)) (factorEq K T))
  rw [E] at H
  exact IntegratingFactor0435.flow H HX HY

theorem initialFlow {K : Point} {F : Point → Point} {l u : Value} {M : Int} {T : Point}
    (MP : 0<M) (F0 : OnBound M F l u) (FA : OnBound M (factor K) l u)
    (DF : GraphBound M (equation K F) l u)
    (DA : GraphBound M (ScalarExpODE0445.law (reflect K)) l u)
    (FC : UniformContinuous F l u) (D : UniformDerivative (equation K F) F l u)
    (H0 : HeightWindow l u (rat (atom 0))) (HT : HeightWindow l u T) :
    F T = point (solution K T) (F (rat (atom 0))) := by
  have D0 := productZero MP F0 FA DF DA FC D
  have P := CompletedExpCut0400.positive (phase K T)
  obtain ⟨a,b,A,AB,_,_,L,U,_,_,_,_⟩ := ProductChart0405.chart P P P
  have B := ReciprocalOrder0330.pointPositive A (Int.le_of_lt AB)
  have E := CutHost.extensional _ _ (ExponentialNegation0410.expNeg (phase K T) A B L U)
  have I : point (solution K T) (factor K T) = rat (atom 1) := by
    rw [factorEq]
    change point (exp (phase K T)) (exp (sub (rat (atom 0)) (phase K T))) = rat (atom 1)
    change point (CompletedDeductiveExp0400.exp (phase K T)) (CompletedDeductiveExp0400.exp (sub (rat (atom 0)) (phase K T))) = rat (atom 1)
    rw [E]
    exact CutHost.extensional _ _ (ProductReciprocal0405.inverse A B L U)
  have C := IntegratingFactor0435.normalized D0 H0 HT I
  have Z := CutHost.extensional _ _ (ScalarExpODE0445.initial (reflect K))
  rw [show factor K (rat (atom 0))=rat (atom 1) from Z,oneLeft] at C
  exact C

#print axioms reflectMul
#print axioms cancel
#print axioms productZero
#print axioms flow
#print axioms initialFlow
end CoefficientPole.ScalarODEUniqueness0450
