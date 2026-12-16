import ScalarShiftExemplar0512
import UniformStockManagement0440
set_option autoImplicit false
namespace CoefficientPole.ScalarJetTensor0516
open ModulusZone (Value)
open CutHost (Point rat sub)
open MovingWindow (atom)
open ProductPoint0405 (point)
open ZeroDerivativeUniform0430 (zeroGraph)
open RealGrid (guess)
open UniformProductRule0440 (OnBound GraphBound UniformContinuous)
open ScalarODEStock0450 (law seed lawBound)
open GenericUniformFTC0430 (UniformDerivative)
open ExponentialProduct0405 (addPoint)
open IntegratingFactor0435 (associate)
open ODEUniformUniqueness0440 (pointComm)
open ScalarODEInitialExists0450 (rightZero addZero constantDerivative)
open NamedGraph (Agree)
/-- Multiplication by an arbitrary fixed completed ordinate commutes
    with the uniform scalar derivative. -/
theorem constantMultiple {K : Point} {F : Point → Point} (D : ScalarODEComplete0450.Solves K F)
    (I : Point) : ScalarODEComplete0450.Solves K (fun T => point (F T) I) := by
  intro l u O
  have D0 : UniformDerivative (law K F) F l u := D l u O
  obtain ⟨S,SP,H0⟩ := ScalarODEStock0450.all K D0 O
  obtain ⟨N,N0,KI⟩ := seed (RealGrid.ready K)
  obtain ⟨B,B0,BI⟩ := seed (RealGrid.ready I)
  let U := max S (N*S+1)
  have SU : S≤U := Int.le_max_left .. 
  have U0 : 0<U := Int.lt_of_lt_of_le SP SU
  have U1 := UniformStockManagement0440.chartMono SU H0
  have UD : GraphBound U (law K F) l u :=
    UniformStockManagement0440.graphMono (Int.le_max_right ..) (lawBound N0 (Int.le_of_lt SP) KI H0)
  have R0 : GraphBound (B+1) zeroGraph l u := by
    intro T V _ Z
    change V=rat (atom 0) at Z
    subst V
    have ZB : BoundedSecantLipschitz0435.TailBound 1 (guess (rat (atom 0))) :=
      UniformDerivativeContinuity0440.boundTransfer (M:=0) AnchoredRateCongruence0410.zeroReady
        ⟨0,fun w G => by obtain ⟨_,_,rfl⟩ := G; exact ⟨by decide,by decide⟩⟩
        (NamedContinuity.close_of_agree (NamedGraph.trans (CutHost.name_exact (rat (atom 0))).1
          (ExponentialNegation0410.constRat (atom 0)) (CompletedExpContinuity0415.nameGuess (rat (atom 0)))) (by decide))
    exact UniformStockManagement0440.stockMono (by omega) ZB
  have BI0 : OnBound (B+1) (fun _ => I) l u :=
    fun _ _ => UniformStockManagement0440.stockMono (by omega) BI
  obtain ⟨M,M0,MS,MI,MD,MZ⟩ := UniformStockManagement0440.combine U0 U1 UD BI0 R0
  have SC := ScalarODEStock0450.continuity K D0 O
  have IC : UniformContinuous (fun _ : Point => I) l u := by
    intro j J
    exact ⟨1,by decide,fun _ _ _ _ _ => NamedContinuity.close_of_agree
      ⟨(RealGrid.ready I).2,(RealGrid.ready I).2⟩ J⟩
  have W := UniformProductRule0440.uniform M0 MS MI MD MZ SC IC
    D0 (constantDerivative I l u)
  intro j J
  obtain ⟨m,MP,U⟩ := W j J
  refine ⟨m,MP,fun T X Y V HT HX HY XY DV TX TY => ?_⟩
  change V=point K ((point (F T) I)) at DV
  have E : V=addPoint (point (point K (F T)) I) (point (F T) (rat (atom 0))) := by
    rw [rightZero,addZero,IntegratingFactor0435.associate]
    exact DV
  exact U T X Y V HT HX HY XY ⟨point K (F T),rat (atom 0),rfl,rfl,E⟩ TX TY


def jet (K : Point) (F : Point → Point) : Nat → Point → Point
  | 0 => F
  | n+1 => fun T => point (jet K F n T) K

/-- Every member of the finite jet tower is itself an actual solution;
    this certifies derivative order n+1 from the derivative graph of
    order n, rather than merely assigning a formal coefficient. -/
theorem jetSolves {K : Point} {F : Point → Point}
    (D : ScalarODEComplete0450.Solves K F) (n : Nat) :
    ScalarODEComplete0450.Solves K (jet K F n) := by
  induction n with
  | zero => exact D
  | succ n IH => exact constantMultiple IH K

theorem derivativeEdge {K : Point} {F : Point → Point}
    (D : ScalarODEComplete0450.Solves K F) (n : Nat) {a b : Value}
    (O : WindowSlope.le a b) :
    UniformDerivative (fun T V => V=jet K F (n+1) T) (jet K F n) a b := by
  intro j J
  obtain ⟨m,M,W⟩ := jetSolves D n a b O j J
  refine ⟨m,M,fun T X Y V HT HX HY XY G TX TY => ?_⟩
  change V=point (jet K F n T) K at G
  exact W T X Y V HT HX HY XY (G.trans (pointComm _ _)) TX TY

theorem subSelf (A : Point) : sub A A = rat (atom 0) := by
  have R := RealGrid.ready A
  have E : Agree (PrimitiveIncrement.difference (guess A) (guess A)) (guess (rat (atom 0))) := by
    apply CofinalSameAgreement0215.agree (PrimitiveIncrement.below R.2 R.2)
      (RealGrid.ready (rat (atom 0))).2
    intro n
    obtain ⟨x,X⟩ := R.1 n
    exact ⟨_,atom 0,PrimitiveIncrement.late.mpr ⟨x,x,X,X,rfl⟩,RealGrid.fixed (atom 0) n,by
      simp only [AdjacentSplice.Same,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg,
        atom,Int.mul_one,Int.neg_mul,Int.add_right_neg,Int.zero_mul]⟩
  have H := ScalarShiftExemplar0512.diffGuess A A
  exact IntegratingFactor0435.eqOfAgree (NamedGraph.trans
    (PrimitiveIncrement.supply R.1 R.1) ⟨H.2,H.1⟩ E)

/-- A consecutive 2×2 minor of the genuine actual scalar jet vanishes.
    This is the rank-one Hankel identity, with no division by a
    coefficient or a solution value. -/
theorem minor (K : Point) (F : Point → Point) (n : Nat) (T : Point) :
    sub (point (jet K F n T) (jet K F (n+2) T))
      (point (jet K F (n+1) T) (jet K F (n+1) T)) = rat (atom 0) := by
  let x := jet K F n T
  have H : point x (point (point x K) K) = point (point x K) (point x K) := by
    rw [pointComm (point x K) K,←associate]
  change sub (point x (point (point x K) K)) (point (point x K) (point x K)) = rat (atom 0)
  rw [H,subSelf]

#print axioms constantMultiple
#print axioms jetSolves
#print axioms derivativeEdge
#print axioms minor
end CoefficientPole.ScalarJetTensor0516
