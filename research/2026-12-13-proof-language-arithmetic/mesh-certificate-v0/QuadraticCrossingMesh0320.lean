import CompletedBranchGlue0320
import QuadraticSingleChartFold0320
import QuadraticFoldImage0320
import GuardedQuadraticQuotient0320
import ControlledMeshSeam0320
import IndependentCentrePin0320
set_option autoImplicit false
namespace CoefficientPole.QuadraticCrossingMesh0320
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Lower Upper Late lower_cutoff)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open QuadraticChange0305 (change)
open QuadraticCriticalSplit0315 (critical)
open QuadraticQuotientMesh0305 (pulled)
open NamedQuotient (name)
open OrderFreeValueIntegral0255 (integral)
open PiecewiseMesh (pair)
open DelayedApproxAgreement0305 (DelayedNear)
open SignedOrderCore (positive mulPos)

theorem delayPair {L R A B : Family} (H : DelayedNear L A) (K : DelayedNear R B) :
    DelayedNear (pair L R) (pair A B) := by
  intro j J n
  have J2 := mulPos (positive 1) J
  obtain ⟨i,I⟩ := H (2*j) J2 n
  obtain ⟨k,K0⟩ := K (2*j) J2 n
  refine ⟨max i k,?_⟩
  rintro _ ⟨q,Q,x,y,X,Y,rfl⟩
  obtain ⟨u,U,E⟩ := I x (lower_cutoff (Nat.le_trans (Nat.le_max_left i k) Q) X)
  obtain ⟨v,V,T⟩ := K0 y (lower_cutoff (Nat.le_trans (Nat.le_max_right i k) Q) Y)
  exact ⟨_,PiecewiseMesh.assemble U V,⟨CircleCompletion.joinNear E.1 T.1,CircleCompletion.joinNear E.2 T.2⟩⟩

/-- An arbitrary source mesh across the critical point has the same
    completed value as the previously verified two-piece construction.
    A single broad guarded quotient chart supplies both branch guards. -/
theorem convex (p q : Row) (l k : Nat) (r s c : Value) {a b d : Value} {U V : Family}
    {h P N : Int}
    (S : 0<c.v) (L : le a (critical s c)) (R : le (critical s c) b)
    (HU : Center a (critical s c) U) (HV : Center (critical s c) b V)
    (E : Upper U (critical s c)) (F : Lower V (critical s c))
    (AL : le (change r s c a) d) (BR : le (change r s c b) d)
    (C : Chart p q l k (change r s c (critical s c)) d
      (constant (change r s c (critical s c))) h P N) :
    let z := critical s c
    let f := change r s c
    let G := ParametricMesh0230.jointRead (pulled p q l k r s c) a b (constant z) U V
    Supply G ∧ Cauchy G ∧
      Agree G (integral p q l k (f z) d (constant (f z)) (name a z f U) (name z b f V)) := by
  let z := critical s c
  let f := change r s c
  let h0 := GuardedQuadraticQuotient0320.ordinate p q l k r s c
  let G := pulled p q l k r s c
  let H : Value → RationalDensity.Graph := fun x t w => AdjacentSplice.Same (h0 x t) w
  have Ali : G = H := by
    funext x t w
    exact propext (GuardedQuadraticQuotient0320.graph p q l k r s c x t w)
  have Board := QuadraticFoldImage0320.convex r s c S (SignedOrderCore.refl _) AL BR
  have Ctrl : FiniteQuotientModulus.Control h0 a b :=
    GuardedQuadraticQuotient0320.control p q l k r s c C Board
  have ZA := BernsteinLocalMargin2140.rationalCenter (x:=z) (a:=a) (b:=z) ⟨L,SignedOrderCore.refl _⟩
  have ZB := BernsteinLocalMargin2140.rationalCenter (x:=z) (a:=z) (b:=b) ⟨SignedOrderCore.refl _,R⟩
  have E' := CompletedSignedQuotientForward0255.separator HU.1 ZA.1 HU.2.1 ZA.2.1
    (PrimitiveRate.right E)
  have F' := CompletedSignedQuotientForward0255.separator ZB.1 HV.1 ZB.2.1 HV.2.1
    (PrimitiveRate.left F)
  obtain ⟨SP,CP,AP⟩ := QuadraticSingleChartFold0320.convexOneChart p q l k r s c S L R HU HV E' F' AL BR C
  change Supply (pair (ParametricMesh0230.jointRead G a z (constant z) U (constant z))
    (ParametricMesh0230.jointRead G z b (constant z) (constant z) V)) at SP
  change Cauchy (pair (ParametricMesh0230.jointRead G a z (constant z) U (constant z))
    (ParametricMesh0230.jointRead G z b (constant z) (constant z) V)) at CP
  change Agree (pair (ParametricMesh0230.jointRead G a z (constant z) U (constant z))
    (ParametricMesh0230.jointRead G z b (constant z) (constant z) V)) _ at AP
  rw [Ali] at SP CP AP
  have Split := ControlledMeshSeam0320.split Ctrl L R
  have ToPair := CompletedMeshSeam0320.delayed (g:=H) (gl:=H) (gr:=H)
    (X:=constant z) L R HU.1 HV.1 E F Split
  have LP := IndependentCentrePin0320.delayed (U:=U) (V:=constant z)
    (SignedOrderCore.refl _) R (z:=z) ⟨L,SignedOrderCore.refl _⟩ Ctrl
  have RP := IndependentCentrePin0320.delayed (U:=constant z) (V:=V)
    L (SignedOrderCore.refl _) (z:=z) ⟨SignedOrderCore.refl _,R⟩ Ctrl
  have D := DelayedApproxAgreement0305.trans ToPair (delayPair LP RP)
  obtain ⟨CC,AA⟩ := DelayedApproxAgreement0305.complete SP CP D
  have O := Spike.Stack.transV L R
  have Z0 := BernsteinLocalMargin2140.rationalCenter (x:=z) ⟨L,R⟩
  have U0 := OrderFreeIntegralRestriction0315.inside (SignedOrderCore.refl _) R HU
  have V0 := OrderFreeIntegralRestriction0315.inside L (SignedOrderCore.refl _) HV
  have SU0 : Supply (ParametricMesh0230.jointRead H a b (constant z) U V) :=
    ParametricMesh0230.supply H O Z0 U0 V0
      (fun x t _ _ TL TR TT TH => ⟨t,h0 x t,TL,TR,TT,TH,rfl⟩) ⟨z,E,F⟩
  have Res := NamedGraph.trans SP AA AP
  change Supply (ParametricMesh0230.jointRead G a b (constant z) U V) ∧
    Cauchy (ParametricMesh0230.jointRead G a b (constant z) U V) ∧
    Agree (ParametricMesh0230.jointRead G a b (constant z) U V) _
  rw [Ali]
  exact ⟨SU0,CC,Res⟩

theorem convexAmbient (p q : Row) (l k : Nat) (r s c : Value) {a b d : Value} {U V : Family}
    {h P N : Int}
    (S : 0<c.v) (L : le a (critical s c)) (R : le (critical s c) b)
    (HU : Center a b U) (HV : Center a b V)
    (E : Upper U (critical s c)) (F : Lower V (critical s c))
    (AL : le (change r s c a) d) (BR : le (change r s c b) d)
    (C : Chart p q l k (change r s c (critical s c)) d
      (constant (change r s c (critical s c))) h P N) :
    let z := critical s c
    let f := change r s c
    let G := ParametricMesh0230.jointRead (pulled p q l k r s c) a b (constant z) U V
    Supply G ∧ Cauchy G ∧
      Agree G (integral p q l k (f z) d (constant (f z)) (name a z f U) (name z b f V)):=
  convex p q l k r s c S L R
    (CompletedBranchGlue0320.halfLeft HU E) (CompletedBranchGlue0320.halfRight HV F) E F AL BR C

theorem returnsZero (p q : Row) (l k : Nat) (r s c : Value) {a b d : Value} {U V : Family}
    {h P N : Int}
    (S : 0<c.v) (L : le a (critical s c)) (R : le (critical s c) b)
    (HU : Center a b U) (HV : Center a b V)
    (E : Upper U (critical s c)) (F : Lower V (critical s c))
    (AL : le (change r s c a) d) (BR : le (change r s c b) d)
    (C : Chart p q l k (change r s c (critical s c)) d
      (constant (change r s c (critical s c))) h P N)
    (K : Agree (name a (critical s c) (change r s c) U) (name (critical s c) b (change r s c) V)) :
    Agree (ParametricMesh0230.jointRead (pulled p q l k r s c) a b (constant (critical s c)) U V)
      (constant (MovingWindow.atom 0)) := by
  let z := critical s c
  let f := change r s c
  have B := QuadraticFoldImage0320.convex r s c S (SignedOrderCore.refl _) AL BR
  have O := Spike.Stack.transV L R
  have D := (B z ⟨L,R⟩).2
  have A := CompletedControlledMap0305.mapCenter L
    (QuadraticQuotientMesh0305.control r s c a z) (CompletedBranchGlue0320.halfLeft HU E)
    (fun x X => B x ⟨X.1,Spike.Stack.transV X.2 R⟩)
  have Z := CompletedControlledMap0305.mapCenter R
    (QuadraticQuotientMesh0305.control r s c z b) (CompletedBranchGlue0320.halfRight HV F)
    (fun x X => B x ⟨Spike.Stack.transV L X.1,X.2⟩)
  have T := (convexAmbient p q l k r s c S L R HU HV E F AL BR C).2.2
  exact NamedGraph.trans (OrderFreeValueIntegral0255.complete p q l k D C A Z).1 T
    (OrderFreeValueIntegral0255.agreesOriented p q l k D C A Z (.zero K))

#print axioms convexAmbient
#print axioms returnsZero
#print axioms delayPair
#print axioms convex
end CoefficientPole.QuadraticCrossingMesh0320
