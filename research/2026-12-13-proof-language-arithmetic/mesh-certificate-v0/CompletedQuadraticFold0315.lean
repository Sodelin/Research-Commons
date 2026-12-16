import QuadraticBranchRates0315
import QuadraticAscendingRate0315
import QuadraticDescendingIntegral0315
import OrderFreeIntegralRestriction0315
set_option autoImplicit false
namespace CoefficientPole.CompletedQuadraticFold0315
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedContinuity (Center close_of_agree)
open NamedGraph (Agree constant)
open WindowSlope (le)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open QuadraticChange0305 (change)
open QuadraticCriticalSplit0315 (critical)
open QuadraticQuotientMesh0305 (pulled control)
open NamedQuotient (name)
open OrderFreeValueIntegral0255 (integral)
open SignedOrderCore (positive mulPos)
open GaugeReplay (carryLe)

theorem constantMap {f : Value → Value} {a b z : Value} (H : NamedQuotient.Controlled f a b)
    (Z : InWindow z a b) : Agree (name a b f (constant z)) (constant (f z)) := by
  have R := BernsteinLocalMargin2140.rationalCenter Z
  have M (j : Int) (J : 0<j) : MetricChart.Close j (name a b f (constant z)) (constant (f z)) := by
    obtain ⟨i,I,T⟩ := CompletedControlledMap0305.mapSample H R.1 J
    exact T z Z (close_of_agree ⟨R.2.1,R.2.1⟩ I)
  constructor <;> intro j J <;> obtain ⟨i,I⟩ := M j J
  · exact ⟨i,fun x y X Y => (I x y X Y).2⟩
  · exact ⟨i,fun x y X Y => (I y x Y X).1⟩

/-- A genuinely turning convex quadratic may be integrated as two completed
    mixed meshes. At the stationary seam neither branch assumes a nonzero
    derivative. Both independently represented images of the seam agree. -/
theorem convex (p q : Row) (l k : Nat) (r s c : Value) {a b d : Value} {U V : Family}
    {h P N h₁ P₁ N₁ h₂ P₂ N₂ : Int}
    (S : 0<c.v) (L : le a (critical s c)) (R : le (critical s c) b)
    (HU : Center a (critical s c) U) (HV : Center (critical s c) b V)
    (E : ∃ w, Upper U w ∧ Lower (constant (critical s c)) w)
    (F : ∃ w, Upper (constant (critical s c)) w ∧ Lower V w)
    (AL : le (change r s c a) d) (BR : le (change r s c b) d)
    (C : Chart p q l k (change r s c (critical s c)) d
      (constant (change r s c (critical s c))) h P N)
    (CL : Chart p q l k (change r s c (critical s c)) (change r s c a)
      (constant (change r s c (critical s c))) h₁ P₁ N₁)
    (CR : Chart p q l k (change r s c (critical s c)) (change r s c b)
      (constant (change r s c (critical s c))) h₂ P₂ N₂) :
    let z := critical s c
    let f := change r s c
    let A := ParametricMesh0230.jointRead (pulled p q l k r s c) a z (constant z) U (constant z)
    let B := ParametricMesh0230.jointRead (pulled p q l k r s c) z b (constant z) (constant z) V
    Supply (PiecewiseMesh.pair A B) ∧ Cauchy (PiecewiseMesh.pair A B) ∧
      Agree (PiecewiseMesh.pair A B) (integral p q l k (f z) d (constant (f z)) (name a z f U) (name z b f V)) := by
  let z := critical s c
  let f := change r s c
  have AS : NonlinearDescendingPush0315.Antitone f a z := by
    intro x y X Y H
    by_cases K : CutAudit.lt x y
    · exact Int.le_of_lt ((QuadraticCriticalSplit0315.convex r s c S).1 x y K Y.2)
    · exact carryLe (QuadraticChangeWindow0305.same r s c
        (Int.le_antisymm H (Int.le_of_not_gt K))) rfl (Int.le_refl _)
  have BS : MonotoneMeshImage0305.Monotone f z b := by
    intro x y X Y H
    by_cases K : CutAudit.lt x y
    · exact Int.le_of_lt ((QuadraticCriticalSplit0315.convex r s c S).2 x y K X.1)
    · exact carryLe rfl (QuadraticChangeWindow0305.same r s c
        (Int.le_antisymm H (Int.le_of_not_gt K))) (Int.le_refl _)
  have AR : ControlledMapOrder0305.ReverseRate f a z :=
    fun j J => ⟨j*j*c.d,mulPos (mulPos J J) c.pos,
      fun x y X Y T => QuadraticBranchRates0315.decreasingLeft r s c S J Y.2 T⟩
  have BT : ControlledMapOrder0305.Rate f z b :=
    fun j J => ⟨j*j*c.d,mulPos (mulPos J J) c.pos,
      fun x y X Y T => QuadraticVertexForm0315.increasingRight r s c S J X.1 T⟩
  have A0 := QuadraticDescendingIntegral0315.imageWindow r s c L AS
  have B0 := QuadraticAscendingRate0315.imageWindow r s c R BS
  have LA := (A0 z ⟨L,SignedOrderCore.refl _⟩).2
  have RB := (B0 z ⟨SignedOrderCore.refl _,R⟩).2
  have OB := Spike.Stack.transV LA AL
  have ZA := BernsteinLocalMargin2140.rationalCenter (x:=z) ⟨L,SignedOrderCore.refl _⟩
  have ZB := BernsteinLocalMargin2140.rationalCenter (x:=z) ⟨SignedOrderCore.refl _,R⟩
  have YA := CompletedControlledMap0305.mapCenter L (control r s c a z) HU A0
  have YB := CompletedControlledMap0305.mapCenter R (control r s c z b) HV B0
  have KA := CompletedControlledMap0305.mapCenter L (control r s c a z) ZA A0
  have KB := CompletedControlledMap0305.mapCenter R (control r s c z b) ZB B0
  have IH := constantMap (f:=f) (control r s c a z) ⟨L,SignedOrderCore.refl _⟩
  have JH := constantMap (f:=f) (control r s c z b) ⟨SignedOrderCore.refl _,R⟩
  obtain ⟨SA,CA,EA⟩ := QuadraticDescendingIntegral0315.underRate p q l k r s c L AS AR ZA HU ZA CL E
  obtain ⟨SB,CB,EB⟩ := QuadraticAscendingRate0315.underRate p q l k r s c R BS BT ZB ZB HV CR F
  have CLA : Chart p q l k (f z) (f a) (name a z f (constant z)) h₁ P₁ N₁ := ⟨KA,CL.2⟩
  have CRB : Chart p q l k (f z) (f b) (name z b f (constant z)) h₂ P₂ N₂ := ⟨KB,CR.2⟩
  have ZLA := BernsteinLocalMargin2140.rationalCenter (x:=f z) ⟨SignedOrderCore.refl _,LA⟩
  have ZRB := BernsteinLocalMargin2140.rationalCenter (x:=f z) ⟨SignedOrderCore.refl _,RB⟩
  have IA := OrderFreeFoldSeams0315.recode p q l k LA CLA CL YA YA KA ZLA IH ⟨YA.2.1,YA.2.1⟩ IH
  have IB := OrderFreeFoldSeams0315.recode p q l k RB CRB CR KB ZRB YB YB JH JH ⟨YB.2.1,YB.2.1⟩
  have RA := OrderFreeIntegralRestriction0315.restrict p q l k OB LA (SignedOrderCore.refl _) AL C CL YA ZLA
  have BR' := OrderFreeIntegralRestriction0315.restrict p q l k OB RB (SignedOrderCore.refl _) BR C CR ZRB YB
  have RA' := NamedGraph.trans (OrderFreeValueIntegral0255.complete p q l k LA CLA YA KA).1 EA
    (NamedGraph.trans (OrderFreeValueIntegral0255.complete p q l k LA CL YA ZLA).1 IA RA)
  have RB' := NamedGraph.trans (OrderFreeValueIntegral0255.complete p q l k RB CRB KB YB).1 EB
    (NamedGraph.trans (OrderFreeValueIntegral0255.complete p q l k RB CR ZRB YB).1 IB BR')
  have YAA := OrderFreeIntegralRestriction0315.inside (SignedOrderCore.refl _) AL YA
  have YBB := OrderFreeIntegralRestriction0315.inside (SignedOrderCore.refl _) BR YB
  exact ⟨PiecewiseMesh.supply.mpr ⟨SA,SB⟩,PiecewiseMesh.close CA CB,
    OrderFreeFoldSeams0315.glue p q l k OB C YAA C.1 YBB SA CA SB CB RA' RB'⟩

#print axioms constantMap
#print axioms convex
end CoefficientPole.CompletedQuadraticFold0315
