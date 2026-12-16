import AnchoredRealConstantConstructive0500
import AnchoredODEUniqueness0450
import ScalarODEInitialExists0450
set_option autoImplicit false
namespace CoefficientPole.AnchoredScalarODEConstructive0500
open ModulusZone (Value)
open CutHost (Point less rat sub)
open MovingWindow (atom)
open ExpUniform0420 (HeightWindow)
open ScalarExpODE0445 (phase)
open ScalarODEUniqueness0450 (factor)
open ExpReflectedDerivative0435 (reflect)
open CompletedDeductiveExp0400 (exp)
open ProductPoint0405 (point)
open AnchoredProduct0450 (At derivativePoint)
open GenericUniformFTC0430 (UniformDerivative)
open RealGrid (guess)
open MetricChart (Close)
open ODEUniformUniqueness0440 (pointComm)
open IntegratingFactor0435 (associate oneLeft)

def SolvesOn (K : Point) (F : Point → Point) (a b : Value) : Prop :=
  ∀ T, HeightWindow a b T → At F a b T (point K (F T))

/-- Restrict a uniform two-endpoint derivative to the ordinary derivative
    with one endpoint fixed at the center. -/
theorem anchored {G : RealTagTree0420.Graph} {P : Point → Point} {a b : Value}
    (D : UniformDerivative G P a b) {T V : Point}
    (HT : HeightWindow a b T) (GV : G T V) : At P a b T V := by
  intro j J
  obtain ⟨m,M,H⟩ := D j J
  have R := (RealGrid.ready T).2
  have C := NamedContinuity.close_of_agree (show NamedGraph.Agree (guess T) (guess T) from ⟨R,R⟩) M
  refine ⟨m,M,fun Y HY O E => ?_⟩
  rcases O with L|R
  · exact H T T Y V HT HT HY L GV C E
  · exact SignedQuotient.change_side.mp (H T Y T V HT HY HT R GV E C)

theorem factorAt (K : Point) {a b : Value} {T : Point} (HT : HeightWindow a b T) :
    At (factor K) a b T (point (reflect K) (factor K T)) :=
  anchored (ScalarExpAll0445.uniform (reflect K) a b) HT rfl

theorem flat {K : Point} {F : Point → Point} {a b : Value}
    (D : SolvesOn K F a b) :
    AnchoredFlat0450.AnchoredZero (fun T => point (factor K T) (F T)) a b := by
  intro T HT
  have QC : ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y, HeightWindow a b Y →
      Close m (guess T) (guess Y) → Close j (guess (factor K Y)) (guess (factor K T)) := by
    intro j J
    obtain ⟨m,M,W⟩ := ScalarODEUniqueness0450.factorContinuous K a b j J
    exact ⟨m,M,fun Y HY B => NamedContinuity.reverse (W T Y HT HY B)⟩
  have I := AnchoredProduct0450.atPoint (D T HT) (factorAt K HT) QC
  have Z : derivativePoint (F T) (factor K T) (point K (F T)) (point (reflect K) (factor K T))
    = AnchoredFlat0450.z := ScalarODEUniqueness0450.cancel K (factor K T) (F T)
  rw [Z] at I
  have C : UniformProductRule0440.primitive F (factor K) = (fun T => point (factor K T) (F T)) :=
    funext fun t => pointComm _ _
  rw [C] at I
  exact I

/-- Ordinary pointwise scalar ODE under the chart bisection-bar principle.
    Neither a common derivative modulus nor a stock/continuity premise
    is imposed on the solution. -/
theorem flow {K : Point} {F : Point → Point} {a b : Value} {X Y : Point}
    (AB : CutAudit.lt a b) (B : GaugeBar.Bar a b)
    (D : SolvesOn K F a b) (HX : HeightWindow a b X) (HY : HeightWindow a b Y) :
    F Y = point (exp (sub (phase K Y) (phase K X))) (F X) := by
  have C := AnchoredRealConstantConstructive0500.constantOn AB B (flat D) HY HX
  let PX := phase K X
  let PY := phase K Y
  have L := CompletedExpCut0400.positive PX
  have U := CompletedExpCut0400.positive PY
  obtain ⟨l,u,LP,LU,_,_,XL,XU,YL,YU,_,_⟩ := ProductChart0405.chart L U U
  have UP := ReciprocalOrder0330.pointPositive LP (Int.le_of_lt LU)
  have NX : factor K X = ReciprocalCutPoint0350.point LP UP XL XU :=
    (ScalarODEUniqueness0450.factorEq K X).trans
      (CutHost.extensional _ _ (ExponentialNegation0410.expNeg PX LP UP XL XU))
  have NY : factor K Y = ReciprocalCutPoint0350.point LP UP YL YU :=
    (ScalarODEUniqueness0450.factorEq K Y).trans
      (CutHost.extensional _ _ (ExponentialNegation0410.expNeg PY LP UP YL YU))
  have INV : point (exp PY) (factor K Y) = rat (atom 1) := by
    rw [NY]
    exact CutHost.extensional _ _ (ProductReciprocal0405.inverse LP UP YL YU)
  have Q : exp (sub PY PX) = point (exp PY) (factor K X) := by
    rw [NX]
    exact CutHost.extensional _ _ (ExponentialQuotient0410.expSub PY PX LP UP XL XU)
  calc
    F Y = point (rat (atom 1)) (F Y) := (oneLeft _).symm
    _ = point (point (exp PY) (factor K Y)) (F Y) := congrArg (fun p => point p (F Y)) INV.symm
    _ = point (exp PY) (point (factor K Y) (F Y)) := associate _ _ _
    _ = point (exp PY) (point (factor K X) (F X)) := congrArg (point (exp PY)) C
    _ = point (point (exp PY) (factor K X)) (F X) := (associate _ _ _).symm
    _ = point (exp (sub PY PX)) (F X) := congrArg (fun p => point p (F X)) Q.symm

theorem uniqueness {K : Point} {F G : Point → Point} {a b : Value} {X Y : Point}
    (AB : CutAudit.lt a b) (B : GaugeBar.Bar a b)
    (DF : SolvesOn K F a b) (DG : SolvesOn K G a b)
    (HX : HeightWindow a b X) (HY : HeightWindow a b Y) (I : F X=G X) :
    F Y=G Y := by
  rw [flow AB B DF HX HY,flow AB B DG HX HY,I]

theorem existsUniqueOn (K X V : Point) {a b : Value} (AB : CutAudit.lt a b)
    (B : GaugeBar.Bar a b) (HX : HeightWindow a b X) :
    ∃ F : Point → Point, SolvesOn K F a b ∧ F X=V ∧
      ∀ G, SolvesOn K G a b → G X=V → ∀ Y, HeightWindow a b Y → G Y=F Y := by
  obtain ⟨F,DF,I,_⟩ := ScalarODEInitialExists0450.existsUniqueAt K X V
  have A : SolvesOn K F a b :=
    fun T HT => anchored (DF a b (Int.le_of_lt AB)) HT rfl
  exact ⟨F,A,I,fun G DG J Y HY => uniqueness AB B DG A HX HY (J.trans I.symm)⟩

#print axioms anchored
#print axioms flat
#print axioms flow
#print axioms uniqueness
#print axioms existsUniqueOn
end CoefficientPole.AnchoredScalarODEConstructive0500
