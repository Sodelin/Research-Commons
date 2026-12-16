import ZeroDerivativeUniform0430
import ProductRule0430
import ProductReciprocal0405
import ExponentialNegation0410
set_option autoImplicit false
namespace CoefficientPole.IntegratingFactor0435
open CutHost (Point less rat)
open ModulusZone (Value)
open MovingWindow (atom)
open RelationalTail (Family Late)
open NamedGraph (Agree)
open RateGate (Ready)
open GenericUniformFTC0430 (UniformDerivative)
open ExpUniform0420 (HeightWindow)
open ZeroDerivativeUniform0430 (zeroGraph)
open ProductPoint0405 (point samples)
open RealGrid (guess)
local notation "prod" => RealLinear.product
local notation "mul" => RealLinear.mul

theorem productReady {A B : Family} (RA : Ready A) (RB : Ready B) : Ready (prod A B) :=
  ⟨RealLinear.supply (RealLinear.center _ _) RA.1 RB.1,
    CompletedHornerArithmetic0055.productCauchy RA.1 RB.1 RA.2 RB.2⟩

theorem productCongr {A B C D : Family} (_RA : Ready A) (_RB : Ready B)
    (RC : Ready C) (RD : Ready D) (AC : Agree A C) (BD : Agree B D) :
    Agree (prod A B) (prod C D) := by
  have Q (j : Int) (J : 0<j) : MetricChart.Close j (prod A B) (prod C D) := by
    obtain ⟨m,M,U⟩ := ProductRule0430.productClose RC RD J
    exact U A B (NamedContinuity.close_of_agree AC M) (NamedContinuity.close_of_agree BD M)
  constructor <;> intro j J <;> obtain ⟨n,N⟩ := Q j J
  · exact ⟨n,fun x y X Y => (N x y X Y).2⟩
  · exact ⟨n,fun y x Y X => (N x y X Y).1⟩

theorem eqOfAgree {X Y : Point} (E : Agree (guess X) (guess Y)) : X=Y := by
  apply CutHost.extensional
  intro p
  have D := FixedSorted.both (RealGrid.supply X) (RealGrid.supply Y) E p
  exact ⟨(RealGrid.tests X p).1.symm.trans (D.1.trans (RealGrid.tests Y p).1),
    (RealGrid.tests X p).2.symm.trans (D.2.trans (RealGrid.tests Y p).2)⟩

private theorem pack {F G : Family} {n : Nat} {x y : Value} (X : Late F n x) (Y : Late G n y) :
    Late (prod F G) n (mul x y) :=
  (RealLinear.center _ _).pack n x y X Y

/-- Exact associativity of independently represented products, without
    asserting that the two families read identical rational sequences. -/
theorem associate (A B C : Point) :
    point (point A B) C = point A (point B C) := by
  have RA := RealGrid.ready A
  have RB := RealGrid.ready B
  have RC := RealGrid.ready C
  have AB := productReady RA RB
  have BC := productReady RB RC
  have L := productReady AB RC
  have R := productReady RA BC
  have E : Agree (prod (samples A B) (guess C)) (prod (guess A) (samples B C)) := by
    apply CofinalSameAgreement0215.agree L.2 R.2
    intro n
    obtain ⟨a,SA⟩ := RA.1 n
    obtain ⟨b,SB⟩ := RB.1 n
    obtain ⟨c,SC⟩ := RC.1 n
    exact ⟨_,_,pack (pack SA SB) SC,pack SA (pack SB SC),by
      simp only [AdjacentSplice.Same,RealLinear.mul,Int.mul_assoc]⟩
  have LF := productCongr AB RC (RealGrid.ready (point A B)) RC
    (ProductPoint0405.nameAgree A B) ⟨RC.2,RC.2⟩
  have RF := productCongr RA BC RA (RealGrid.ready (point B C))
    ⟨RA.2,RA.2⟩ (ProductPoint0405.nameAgree B C)
  apply eqOfAgree
  exact NamedGraph.trans (ProductPoint0405.ready (point A B) C).1
    ⟨(ProductPoint0405.nameAgree (point A B) C).2,(ProductPoint0405.nameAgree (point A B) C).1⟩
    (NamedGraph.trans L.1 ⟨LF.2,LF.1⟩ (NamedGraph.trans R.1 E
      (NamedGraph.trans (ProductPoint0405.ready A (point B C)).1 RF (ProductPoint0405.nameAgree A (point B C)))))

theorem oneLeft (A : Point) : point (rat (atom 1)) A = A := by
  have R := RealGrid.ready A
  have P := ProductPoint0405.ready (rat (atom 1)) A
  have E : Agree (samples (rat (atom 1)) A) (guess A) := by
    apply CofinalSameAgreement0215.agree P.2 R.2
    intro n
    obtain ⟨v,V⟩ := R.1 n
    exact ⟨_,v,ProductPoint0405.fromCoordinates (RealGrid.fixed (atom 1) n) V,V,by
      simp only [AdjacentSplice.Same,RealLinear.mul,atom,Int.one_mul]⟩
  have G := ProductPoint0405.nameAgree (rat (atom 1)) A
  exact eqOfAgree (NamedGraph.trans P.1 ⟨G.2,G.1⟩ E)

theorem leftInverse {A : Point} (H : less (rat (atom 0)) A) :
    ∃ B : Point, point B A = rat (atom 1) := by
  obtain ⟨a,b,PA,AB,_,_,AL,AU,_,_,_,_⟩ := ProductChart0405.chart H H H
  have PB := ReciprocalOrder0330.pointPositive PA (Int.le_of_lt AB)
  let B := ReciprocalCutPoint0350.point PA PB AL AU
  have O := CutHost.extensional _ _ (ProductReciprocal0405.inverse PA PB AL AU)
  refine ⟨B,?_⟩
  have R := ProductPoint0405.ready B A
  have S := ProductPoint0405.ready A B
  have E : Agree (samples B A) (samples A B) := by
    apply CofinalSameAgreement0215.agree R.2 S.2
    intro n
    obtain ⟨a0,A0⟩ := RealGrid.supply A n
    obtain ⟨b0,B0⟩ := RealGrid.supply B n
    exact ⟨_,_,pack B0 A0,pack A0 B0,by
      simp only [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm a0.v b0.v,Int.mul_comm a0.d b0.d]⟩
  have N := ProductPoint0405.nameAgree B A
  exact (eqOfAgree (NamedGraph.trans R.1 ⟨N.2,N.1⟩
    (NamedGraph.trans S.1 E (ProductPoint0405.nameAgree A B)))).trans O

/-- Integrating-factor uniqueness with the derivative-zero certificate
    as explicit premise. The original function is recovered exactly by
    multiplying its constant normalized value by the inverse at the
    evaluation point, even if the two endpoints are not apart. -/
theorem normalized {A F : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative zeroGraph (fun T => point (A T) (F T)) l u)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
    {B : Point} (Inv : point B (A Y) = rat (atom 1)) :
    F Y = point B (point (A X) (F X)) := by
  have E := CutHost.extensional _ _ (ZeroDerivativeUniform0430.constancy D HX HY)
  rw [E,←associate,Inv,oneLeft]

/-- Positive factors, in particular exp of any completed phase, always
    have an inverse; no additional caller chart or positivity margin is
    needed in the exponential case. -/
theorem exponential {phase F : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative zeroGraph (fun T => point (CompletedDeductiveExp0400.exp (phase T)) (F T)) l u)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y) :
    ∃ B : Point,
      point B (CompletedDeductiveExp0400.exp (phase Y)) = rat (atom 1) ∧
      F Y = point B (point (CompletedDeductiveExp0400.exp (phase X)) (F X)) := by
  obtain ⟨B,I⟩ := leftInverse (CompletedExpCut0400.positive (phase Y))
  exact ⟨B,I,normalized D HX HY I⟩

/-- Canonical integrating-factor conclusion with no chosen real inverse:
    multiplying by exp(-phase) reduces the law to zero derivative, so
    F(Y)=exp(phase(Y)-phase(X))*F(X). -/
theorem flow {phase F : Point → Point} {l u : Value} {X Y : Point}
    (D : UniformDerivative zeroGraph
      (fun T => point (CompletedDeductiveExp0400.exp (CutHost.sub (rat (atom 0)) (phase T))) (F T)) l u)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y) :
    F Y = point (CompletedDeductiveExp0400.exp (CutHost.sub (phase Y) (phase X))) (F X) := by
  have PX := CompletedExpCut0400.positive (phase X)
  have PY := CompletedExpCut0400.positive (phase Y)
  obtain ⟨a,b,PA,AB,_,_,XL,XU,YL,YU,_,_⟩ := ProductChart0405.chart PX PY PY
  have PB := ReciprocalOrder0330.pointPositive PA (Int.le_of_lt AB)
  have NX := CutHost.extensional _ _ (ExponentialNegation0410.expNeg (phase X) PA PB XL XU)
  have NY := CutHost.extensional _ _ (ExponentialNegation0410.expNeg (phase Y) PA PB YL YU)
  have I : point (CompletedDeductiveExp0400.exp (phase Y)) (CompletedDeductiveExp0400.exp (CutHost.sub (rat (atom 0)) (phase Y))) = rat (atom 1) := by
    rw [NY]
    exact CutHost.extensional _ _ (ProductReciprocal0405.inverse PA PB YL YU)
  have O := normalized D HX HY I
  have Q := CutHost.extensional _ _ (ExponentialQuotient0410.expSub (phase Y) (phase X) PA PB XL XU)
  rw [O,←associate,NX]
  exact congrArg (fun A => point A (F X)) Q.symm

theorem unique {phase F G : Point → Point} {l u : Value} {X Y : Point}
    (DF : UniformDerivative zeroGraph
      (fun T => point (CompletedDeductiveExp0400.exp (CutHost.sub (rat (atom 0)) (phase T))) (F T)) l u)
    (DG : UniformDerivative zeroGraph
      (fun T => point (CompletedDeductiveExp0400.exp (CutHost.sub (rat (atom 0)) (phase T))) (G T)) l u)
    (HX : HeightWindow l u X) (HY : HeightWindow l u Y)
    (initial : CutHost.Same (F X) (G X)) : CutHost.Same (F Y) (G Y) := by
  rw [flow DF HX HY,flow DG HX HY,CutHost.extensional _ _ initial]
  exact fun _ => ⟨Iff.rfl,Iff.rfl⟩

#print axioms associate
#print axioms oneLeft
#print axioms leftInverse
#print axioms normalized
#print axioms exponential
#print axioms flow
#print axioms unique
end CoefficientPole.IntegratingFactor0435
