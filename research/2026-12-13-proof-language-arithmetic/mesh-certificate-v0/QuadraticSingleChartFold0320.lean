import SubchartGuard0320
set_option autoImplicit false
namespace CoefficientPole.QuadraticSingleChartFold0320
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open QuadraticChange0305 (change)
open QuadraticCriticalSplit0315 (critical)
open QuadraticQuotientMesh0305 (pulled)
open NamedQuotient (name)
open OrderFreeValueIntegral0255 (integral)
open GaugeReplay (carryLe)

theorem convexOneChart (p q : Row) (l k : Nat) (r s c : Value) {a b d : Value} {U V : Family}
    {h P N : Int}
    (S : 0<c.v) (L : le a (critical s c)) (R : le (critical s c) b)
    (HU : Center a (critical s c) U) (HV : Center (critical s c) b V)
    (E : ∃ w, Upper U w ∧ Lower (constant (critical s c)) w)
    (F : ∃ w, Upper (constant (critical s c)) w ∧ Lower V w)
    (AL : le (change r s c a) d) (BR : le (change r s c b) d)
    (C : Chart p q l k (change r s c (critical s c)) d
      (constant (change r s c (critical s c))) h P N)
    :
    let z := critical s c
    let f := change r s c
    let A := ParametricMesh0230.jointRead (pulled p q l k r s c) a z (constant z) U (constant z)
    let B := ParametricMesh0230.jointRead (pulled p q l k r s c) z b (constant z) (constant z) V
    Supply (PiecewiseMesh.pair A B) ∧ Cauchy (PiecewiseMesh.pair A B) ∧
      Agree (PiecewiseMesh.pair A B) (integral p q l k (f z) d (constant (f z)) (name a z f U) (name z b f V)) := by
  let z := critical s c
  let f := change r s c
  have anti : NonlinearDescendingPush0315.Antitone f a z := by
    intro u v U W H
    by_cases K : CutAudit.lt u v
    · exact Int.le_of_lt ((QuadraticCriticalSplit0315.convex r s c S).1 u v K W.2)
    · exact carryLe (QuadraticChangeWindow0305.same r s c (Int.le_antisymm H (Int.le_of_not_gt K)))
        rfl (Int.le_refl _)
  have mono : MonotoneMeshImage0305.Monotone f z b := by
    intro u v U W H
    by_cases K : CutAudit.lt u v
    · exact Int.le_of_lt ((QuadraticCriticalSplit0315.convex r s c S).2 u v K U.1)
    · exact carryLe rfl (QuadraticChangeWindow0305.same r s c (Int.le_antisymm H (Int.le_of_not_gt K)))
        (Int.le_refl _)
  have LA := (QuadraticDescendingIntegral0315.imageWindow r s c L anti z ⟨L,SignedOrderCore.refl _⟩).2
  have RB := (QuadraticAscendingRate0315.imageWindow r s c R mono z ⟨SignedOrderCore.refl _,R⟩).2
  have CL := SubchartGuard0320.restrict p q l k (SignedOrderCore.refl _) AL C
    (BernsteinLocalMargin2140.rationalCenter (x:=f z) ⟨SignedOrderCore.refl _,LA⟩)
  have CR := SubchartGuard0320.restrict p q l k (SignedOrderCore.refl _) BR C
    (BernsteinLocalMargin2140.rationalCenter (x:=f z) ⟨SignedOrderCore.refl _,RB⟩)
  exact CompletedQuadraticFold0315.convex p q l k r s c S L R HU HV E F AL BR C CL CR

#print axioms convexOneChart
end CoefficientPole.QuadraticSingleChartFold0320
