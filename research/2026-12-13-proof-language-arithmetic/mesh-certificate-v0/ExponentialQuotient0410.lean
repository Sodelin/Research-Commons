import CompletedLogQuotient0410
set_option autoImplicit false
namespace CoefficientPole.ExponentialQuotient0410
open ModulusZone (Value)
open CutHost (Point sub name)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph integrable)
open ProductChart0405 (insideFromCuts)
open PrimitiveIncrement (difference)
open CompletedDeductiveExp0400 (exp)
open CompletedLogQuotient0410 (quotient)

theorem heightDifference (T S : Point) : Agree (difference (name T) (name S)) (name (sub T S)) := by
  have A := CutHost.name_exact T
  have B := CutHost.name_exact S
  exact CutHost.agree (PrimitiveIncrement.supply A.1 B.1) (CutHost.sub_rep A.1 B.1 A.2.2 B.2.2)

/-- Addition/subtraction is on the actual completed height points;
    the quotient is the actual independent-sample product with the reciprocal. -/
theorem expSub (T S : Point) {l u : Value} (L0 : 0<l.v) (U0 : 0<u.v)
    (L : (exp S).L l) (U : (exp S).U u) :
    CutHost.Same (exp (sub T S)) (quotient (exp T) L0 U0 L U) := by
  let X := exp T
  let Y := exp S
  obtain ⟨a,b,A,AB,A1,B1,XL,XU,YL,YU,ZL,ZU,R⟩ :=
    CompletedLogQuotient0410.commonChart (CompletedExpCut0400.positive T) L0 U0 L U
  let O := ChartFreeDirectedFTC.inside_rat A1 B1
  let HX := insideFromCuts XL XU
  let HY := insideFromCuts YL YU
  let HZ := insideFromCuts ZL ZU
  have XX := ExponentialProduct0405.rateOn A AB O HX (CompletedDeductiveExp0400.every T)
  have YY := ExponentialProduct0405.rateOn A AB O HY (CompletedDeductiveExp0400.every S)
  have S0 := PrimitiveIncrement.supply (LogSeamCuts0345.ready (integrable A AB) O HX).1
    (LogSeamCuts0345.ready (integrable A AB) O HY).1
  have S1 := PrimitiveIncrement.supply (CutHost.name_exact T).1 (CutHost.name_exact S).1
  have E := NamedGraph.trans S1
    (NamedGraph.trans S0 ⟨R.2,R.1⟩ (PrimitiveIncrement.congr XX YY)) (heightDifference T S)
  exact CompletedDeductiveExp0400.unique (CompletedDeductiveExp0400.every (sub T S)) ⟨a,b,A,AB,O,HZ,E⟩

#print axioms heightDifference
#print axioms expSub
end CoefficientPole.ExponentialQuotient0410
