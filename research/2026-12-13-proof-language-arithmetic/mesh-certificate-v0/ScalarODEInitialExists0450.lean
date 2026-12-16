import ScalarODEStock0450
import ScalarODEComplete0450
import UniformStockManagement0440
set_option autoImplicit false
namespace CoefficientPole.ScalarODEInitialExists0450
open ModulusZone (Value)
open CutHost (Point less rat)
open MovingWindow (atom)
open NamedGraph (Agree)
open RelationalTail (Family Late lower_cutoff)
open RateGate (Ready)
open RealGrid (guess)
open GenericUniformFTC0430 (UniformDerivative secant)
open ExpUniform0420 (HeightWindow)
open ProductPoint0405 (point)
open ScalarExpODE0445 (solution)
open ExponentialProduct0405 (addPoint)
open ZeroDerivativeUniform0430 (zeroGraph)
open UniformProductRule0440 (OnBound GraphBound UniformContinuous)
open ScalarODEStock0450 (law seed lawBound)

theorem constantDerivative (I : Point) (l u : Value) :
    UniformDerivative zeroGraph (fun _ => I) l u := by
  intro j J
  refine ⟨1,by decide,fun T A B V _ _ _ AB Z _ _ => ?_⟩
  change V=rat (atom 0) at Z
  subst V
  have RA := RealGrid.ready A
  have RB := RealGrid.ready B
  have RI := RealGrid.ready I
  have U := WindowRate.wide AB
  have C := ProductSecant0430.readyRate RA RI RB RI (.inl U)
  have E : Agree (guess (rat (atom 0))) (secant (fun _ => I) A B) := by
    apply CofinalSameAgreement0215.agree (RealGrid.ready (rat (atom 0))).2 C.2
    rintro n
    obtain ⟨k,K,d,D⟩ := U
    let m := max d n
    obtain ⟨x,X⟩ := RA.1 m
    obtain ⟨y,Y⟩ := RB.1 m
    obtain ⟨v,U0⟩ := RI.1 n
    have XY := RelationalTail.pos K (D x y (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff (Nat.le_max_left ..) Y))
    have N : ¬AdjacentSplice.Same x y := fun H => Int.ne_of_lt XY H
    refine ⟨atom 0,atom 0,RealGrid.fixed _ n,SignedQuotient.late.mpr
      ⟨x,v,y,v,lower_cutoff (Nat.le_max_right ..) X,U0,lower_cutoff (Nat.le_max_right ..) Y,U0,N,?_⟩,rfl⟩
    simp only [AdjacentSplice.Same,WindowSlope.area,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg,atom,Int.mul_zero,
      Int.neg_mul,Int.add_right_neg,Int.zero_mul]
  exact NamedContinuity.close_of_agree E J

theorem rightZero (A : Point) : point A (rat (atom 0)) = rat (atom 0) := by
  have P := ProductPoint0405.ready A (rat (atom 0))
  have E : Agree (ProductPoint0405.samples A (rat (atom 0))) (guess (rat (atom 0))) := by
    apply CofinalSameAgreement0215.agree P.2 (RealGrid.ready (rat (atom 0))).2
    intro n
    obtain ⟨x,X⟩ := RealGrid.supply A n
    have Z := RealGrid.fixed (atom 0) n
    exact ⟨_,_,ProductPoint0405.fromCoordinates X Z,Z,by simp only [AdjacentSplice.Same,
      RealLinear.mul,atom,Int.mul_zero,Int.zero_mul]⟩
  apply IntegratingFactor0435.eqOfAgree
  have W := ProductPoint0405.nameAgree A (rat (atom 0))
  exact NamedGraph.trans P.1 ⟨W.2,W.1⟩ E

theorem addZero (A : Point) : addPoint A (rat (atom 0)) = A := by
  let Z := rat (atom 0)
  let S := addPoint A Z
  have P := ExponentialProduct0405.sumReady A Z
  have RA := CutHost.name_exact A
  have RZ := CutHost.name_exact Z
  have H := ExponentialNegation0410.constRat (atom 0)
  have Q := AnchoredRateCongruence0410.zeroReady
  have E : Agree (ExponentialProduct0405.sums A Z) (CutHost.name A) := by
    have L := DirectedWindowCalculus.pair_agree (show Agree (CutHost.name A) _ from ⟨RA.2.1,RA.2.1⟩)
      (show Agree (CutHost.name Z) _ from ⟨H.2,H.1⟩)
    apply NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨RA.1,Q.1⟩) L
    apply CofinalSameAgreement0215.agree (PiecewiseMesh.close RA.2.1 Q.2) RA.2.1
    intro n
    obtain ⟨x,X⟩ := RA.1 n
    exact ⟨_,x,PiecewiseMesh.assemble X ⟨n,Nat.le_refl _,rfl⟩,X,by
      simp only [AdjacentSplice.Same,EndpointMotion.add,AdjacentSplice.plus,atom,Int.mul_one,Int.zero_mul,Int.add_zero]⟩
  have WR := ExponentialProduct0405.sumRead A Z
  have T := NamedGraph.trans P.1 ⟨WR.2,WR.1⟩ E
  have WS := CompletedExpContinuity0415.nameGuess S
  exact IntegratingFactor0435.eqOfAgree (NamedGraph.trans (CutHost.name_exact S).1 ⟨WS.2,WS.1⟩
    (NamedGraph.trans RA.1 T (CompletedExpContinuity0415.nameGuess A)))

def initialSolution (K I T : Point) : Point := point (solution K T) I

theorem initial (K I : Point) : initialSolution K I (rat (atom 0)) = I := by
  unfold initialSolution
  rw [CutHost.extensional _ _ (ScalarExpODE0445.initial K),IntegratingFactor0435.oneLeft]

theorem derivative (K I : Point) (l u : Value) :
    UniformDerivative (law K (initialSolution K I)) (initialSolution K I) l u := by
  obtain ⟨a,b,C⟩ := ScalarExpODE0445.phaseChart K l u
  obtain ⟨S,SP,H⟩ := ExpUniformStocks0440.exponential a b
  have H0 : OnBound S (solution K) l u := fun T WT => H (ScalarExpODE0445.phase K T) (C T WT)
  obtain ⟨N,N0,KI⟩ := seed (RealGrid.ready K)
  obtain ⟨B,B0,BI⟩ := seed (RealGrid.ready I)
  let U := max S (N*S+1)
  have SU : S≤U := Int.le_max_left .. 
  have U0 : 0<U := Int.lt_of_lt_of_le SP SU
  have U1 := UniformStockManagement0440.chartMono SU H0
  have UD : GraphBound U (ScalarExpODE0445.law K) l u :=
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
  have SC : UniformContinuous (solution K) l u := by
    intro j J
    obtain ⟨r,R,W⟩ := ExpUniformStocks0440.metricExp a b j J
    obtain ⟨m,MP,P⟩ := ScalarExpODE0445.phaseContinuous K l u r R
    exact ⟨m,MP,fun X Y HX HY E => W _ _ (C X HX) (C Y HY) (P X Y HX HY E)⟩
  have IC : UniformContinuous (fun _ : Point => I) l u := by
    intro j J
    exact ⟨1,by decide,fun _ _ _ _ _ => NamedContinuity.close_of_agree
      ⟨(RealGrid.ready I).2,(RealGrid.ready I).2⟩ J⟩
  have W := UniformProductRule0440.uniform M0 MS MI MD MZ SC IC
    (ScalarExpAll0445.uniform K l u) (constantDerivative I l u)
  intro j J
  obtain ⟨m,MP,U⟩ := W j J
  refine ⟨m,MP,fun T X Y V HT HX HY XY DV TX TY => ?_⟩
  change V=point K (initialSolution K I T) at DV
  have E : V=addPoint (point (point K (solution K T)) I) (point (solution K T) (rat (atom 0))) := by
    rw [rightZero,addZero,IntegratingFactor0435.associate]
    exact DV
  exact U T X Y V HT HX HY XY ⟨point K (solution K T),rat (atom 0),rfl,rfl,E⟩ TX TY

theorem solves (K I : Point) : ScalarODEComplete0450.Solves K (initialSolution K I) :=
  fun l u _ => derivative K I l u

/-- Every prescribed initial point and value determine one global
    chartwise-uniform solution. The anchor and the solution may have
    unrelated completed names, and the coefficient may cross zero. -/
theorem existsUniqueAt (K X V : Point) :
    ∃ F : Point → Point, ScalarODEComplete0450.Solves K F ∧ F X = V ∧
      ∀ G, ScalarODEComplete0450.Solves K G → G X = V → G=F := by
  obtain ⟨B,IB⟩ := IntegratingFactor0435.leftInverse
    (CompletedExpCut0400.positive (ScalarExpODE0445.phase K X))
  let I := point B V
  let F := initialSolution K I
  have S := solves K I
  have H : F X = V := by
    change point (solution K X) (point B V) = V
    change point B (solution K X) = rat (atom 1) at IB
    rw [←IntegratingFactor0435.associate,ODEUniformUniqueness0440.pointComm (solution K X) B,
      IB,IntegratingFactor0435.oneLeft]
  exact ⟨F,S,H,fun G SG HX => ScalarODEComplete0450.unique SG S (HX.trans H.symm)⟩

#print axioms constantDerivative
#print axioms initial
#print axioms derivative
#print axioms existsUniqueAt
end CoefficientPole.ScalarODEInitialExists0450
