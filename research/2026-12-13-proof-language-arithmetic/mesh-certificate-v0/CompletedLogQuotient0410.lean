import ProductReciprocal0405
import ExponentialProduct0405
import SignedRationalLogQuotient0405
import CutSub
set_option autoImplicit false
namespace CoefficientPole.CompletedLogQuotient0410
open ModulusZone (Value)
open MovingWindow (atom)
open CutHost (Point less rat)
open CutAudit (lt)
open WindowSlope (le)
open ClosureTag (Inside)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph integrable)
open PiecewiseMesh (pair)
open PrimitiveIncrement (difference)
open ProductChart0405 (insideFromCuts)
open OrientedCut (reverse)
open SignedOrderCore (refl weak)

abbrev inverse {Y : Point} {l u : Value} (L0 : 0<l.v) (U0 : 0<u.v) (L : Y.L l) (U : Y.U u) : Point :=
  ReciprocalCutPoint0350.point L0 U0 L U

def quotient (X : Point) {Y : Point} {l u : Value} (L0 : 0<l.v) (U0 : 0<u.v)
    (L : Y.L l) (U : Y.U u) : Point :=
  ProductPoint0405.point X (inverse L0 U0 L U)

theorem reverseOn {a b : Value} {Y : Point} {l u : Value}
    (A : 0<a.v) (AB : lt a b) (O : Inside a b (rat (atom 1)))
    (L0 : 0<l.v) (U0 : 0<u.v) (L : Y.L l) (U : Y.U u)
    (Y0 : Inside a b Y) (V0 : Inside a b (inverse L0 U0 L U)) :
    Agree (intrinsic graph O V0) (reverse (intrinsic graph O Y0)) := by
  obtain ⟨c,d,C,CD,C1,D1,YL,YU,VL,VU,R⟩ := ProductReciprocal0405.reverseLog L0 U0 L U
  let O' := ChartFreeDirectedFTC.inside_rat C1 D1
  let Y' := insideFromCuts YL YU
  let V' := insideFromCuts VL VU
  have G := ExponentialProduct0405.chartAgree A AB C CD O O' V0 V'
  have H := ExponentialProduct0405.chartAgree C CD A AB O' O Y' Y0
  have I := integrable C CD
  exact NamedGraph.trans (OrientedCut.supply (LogSeamCuts0345.ready I O' Y').1)
    (NamedGraph.trans (LogSeamCuts0345.ready I O' V').1 G R) (OrientedCompletedIncrement0225.reverseAgree H)

/-- Arbitrary independently represented positive completed X and Y;
    the target is the actual product of X with the reciprocal cut of Y. -/
theorem onChart {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (A1 : le a (atom 1)) (B1 : le (atom 1) b)
    {l u : Value} (L0 : 0<l.v) (U0 : 0<u.v) (L : Y.L l) (U : Y.U u)
    (XL : X.L a) (XU : X.U b) (YL : Y.L a) (YU : Y.U b)
    (VL : (inverse L0 U0 L U).L a) (VU : (inverse L0 U0 L U).U b)
    (ZL : (quotient X L0 U0 L U).L a) (ZU : (quotient X L0 U0 L U).U b) :
    let O := ChartFreeDirectedFTC.inside_rat A1 B1
    Agree (difference (intrinsic graph O (insideFromCuts XL XU))
      (intrinsic graph O (insideFromCuts YL YU))) (intrinsic graph O (insideFromCuts ZL ZU)) := by
  let O := ChartFreeDirectedFTC.inside_rat A1 B1
  let HX := insideFromCuts XL XU
  let HY := insideFromCuts YL YU
  let HV := insideFromCuts VL VU
  have R := reverseOn A AB O L0 U0 L U HY HV
  have P := CompletedLogProduct0405.onChart A AB A1 B1 XL XU VL VU ZL ZU
  have X0 := LogSeamCuts0345.ready (integrable A AB) O HX
  have V0 := LogSeamCuts0345.ready (integrable A AB) O HV
  have E := DirectedWindowCalculus.pair_agree (show Agree (intrinsic graph O HX) (intrinsic graph O HX) from ⟨X0.2,X0.2⟩)
    ⟨R.2,R.1⟩
  change Agree (difference (intrinsic graph O HX) (intrinsic graph O HY)) _
  rw [←SignedRationalLogQuotient0405.pairNeg]
  exact NamedGraph.trans (PiecewiseMesh.supply.mpr ⟨X0.1,V0.1⟩) E P

private theorem invPositive {Y : Point} {l u : Value} (L0 : 0<l.v) (U0 : 0<u.v)
    (L : Y.L l) (U : Y.U u) : less (rat (atom 0)) (inverse L0 U0 L U) := by
  have P := ReciprocalOrder0330.invPositive U0
  have Q : le (atom 0) (RationalProgram.inv u) := by
    change 0*(RationalProgram.inv u).d ≤ (RationalProgram.inv u).v*1
    rw [Int.zero_mul,Int.mul_one]
    exact Int.le_of_lt P
  exact CutHost.left.mpr (CutAudit.down (inverse L0 U0 L U).core Q (ReciprocalCutPoint0350.endpoints L0 U0 L U).1)

theorem commonChart {X Y : Point} (P : less (rat (atom 0)) X)
    {l u : Value} (L0 : 0<l.v) (U0 : 0<u.v) (L : Y.L l) (U : Y.U u) :
    ∃ (a b : Value) (A : 0<a.v) (AB : lt a b) (A1 : le a (atom 1)) (B1 : le (atom 1) b)
      (XL : X.L a) (XU : X.U b) (YL : Y.L a) (YU : Y.U b)
      (ZL : (quotient X L0 U0 L U).L a) (ZU : (quotient X L0 U0 L U).U b),
      let O := ChartFreeDirectedFTC.inside_rat A1 B1
      Agree (difference (intrinsic graph O (insideFromCuts XL XU))
        (intrinsic graph O (insideFromCuts YL YU))) (intrinsic graph O (insideFromCuts ZL ZU)) := by
  let V := inverse L0 U0 L U
  let Z := quotient X L0 U0 L U
  have T := invPositive L0 U0 L U
  obtain ⟨a,b,A,AB,A1,B1,XL,XU,VL,VU,ZL,ZU⟩ := ProductChart0405.chart P T (ProductPoint0405.positive P T)
  obtain ⟨c,CA,CL,CC⟩ := BoundedSeam.smaller a l
  have C : 0<c.v := CC.elim (fun H => H.symm ▸ A) (fun H => H.symm ▸ L0)
  obtain ⟨d,BD,UD⟩ : ∃ d, le b d ∧ le u d := by
    rcases Int.le_total (b.v*u.d) (u.v*b.d) with E|E
    · exact ⟨u,E,refl _⟩
    · exact ⟨b,refl _,E⟩
  have CD := TubePatch.smaller (TubePatch.larger CA AB) BD
  have C1 := FamilyFTC.trans CA A1
  have D1 := FamilyFTC.trans B1 BD
  have XL0 := CutAudit.down X.core CA XL
  have XU0 := CutAudit.up X.core BD XU
  have YL0 := CutAudit.down Y.core CL L
  have YU0 := CutAudit.up Y.core UD U
  have VL0 := CutAudit.down V.core CA VL
  have VU0 := CutAudit.up V.core BD VU
  have ZL0 := CutAudit.down Z.core CA ZL
  have ZU0 := CutAudit.up Z.core BD ZU
  exact ⟨c,d,C,CD,C1,D1,XL0,XU0,YL0,YU0,ZL0,ZU0,
    onChart C CD C1 D1 L0 U0 L U XL0 XU0 YL0 YU0 VL0 VU0 ZL0 ZU0⟩

#print axioms reverseOn
#print axioms onChart
#print axioms commonChart
end CoefficientPole.CompletedLogQuotient0410
