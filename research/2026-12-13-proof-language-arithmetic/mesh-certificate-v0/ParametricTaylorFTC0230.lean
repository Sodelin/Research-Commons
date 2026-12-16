import DerivativeJetMeshNear0230
import ControlledTaylorJetFTC0230
import ParametricMesh0230
import FiniteTaylorJetFTC0230
import UniformTaylorIncrement0230
import JointDerivativeMeshAgreement0225
set_option autoImplicit false
namespace CoefficientPole.ParametricTaylorFTC0230
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late Upper Lower)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open MetricChart (Close)
open DerivativeSeriesChart0155 (Chart)
open FiniteTaylorJetFTC0230 (graph atPoint primeRead)
open ControlledQuotientJets0050 (ListControl)
open HigherQuotientRemainder0050 (slots)
open RationalJetPrefix0055 (jet)
open CofinalError0105 (prefixName)
open NamedBivariatePolynomial0030 (evaluate)
open PrimitiveIncrement (difference)
open SignedOrderCore (positive mulPos)
open WindowSlope (le)
open ParametricMesh0230 (jointRead target)
open CompletedOffCenterSecant0215 (completeValue)

def list (p q : Row) (l k j : Nat) (x : Value) := jet (slots q k x) (slots p l x) j

def truncation (p q : Row) (l k m : Nat) (a b : Value) (X U V : Family) : Family :=
  jointRead (graph (list p q l k (m+1))) a b X U V

theorem endpoint (p q : Row) (l k m : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y)
    (L : ListControl a b (fun x _ => list p q l k (m+1) x)) :
    Agree (evaluate a b (atPoint (list p q l k (m+1))) X Y)
      (prefixName p q l k a b X Y (m+1)) := by
  have H := C.1
  have S := C.2.1
  have G := C.2.2.2.2.1
  have A := NamedBivariatePolynomial0030.completion
    (CompletedTaylorCleared0055.evalControl L CompletedTaylorCleared0055.dispControl) O H HY
  obtain ⟨DS,DC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O H HY
  have B := CompletedHornerArithmetic0055.completed DS DC _
    (CompletedJetWitness0055.available p q l k (m+1) S O H G)
  apply CofinalSameAgreement0215.agree A.2 B.2
  intro i
  obtain ⟨x,XL,XU,CX⟩ := NamedContinuity.approximate O H (positive i)
  obtain ⟨y,YL,YU,CY⟩ := NamedContinuity.approximate O HY (positive i)
  have W := CompletedHornerArithmetic0055.witness
    (H:=evaluate a b SymbolicResidual0015.disp X Y)
    ⟨i,Nat.le_refl _,x,y,⟨XL,XU⟩,⟨YL,YU⟩,CX,CY,rfl⟩ _ _
    (CompletedJetWitness0055.witness p q l k (m+1) (Nat.le_refl _) ⟨XL,XU⟩ CX)
  exact ⟨_,_,⟨i,Nat.le_refl _,x,y,⟨XL,XU⟩,⟨YL,YU⟩,CX,CY,rfl⟩,W,rfl⟩

theorem finite (p q : Row) (l k m : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (L : ListControl a b (fun x _ => list p q l k (m+1) x))
    (E : ∃ r, Upper U r ∧ Lower V r) :
    Supply (truncation p q l k m a b X U V) ∧ Cauchy (truncation p q l k m a b X U V) ∧
    Agree (truncation p q l k m a b X U V)
      (difference (prefixName p q l k a b X V (m+1)) (prefixName p q l k a b X U (m+1))) := by
  let F := list p q l k (m+1)
  have A := NamedBivariatePolynomial0030.completion
    (CompletedTaylorCleared0055.evalControl L CompletedTaylorCleared0055.dispControl) O C.1 HU
  have B := NamedBivariatePolynomial0030.completion
    (CompletedTaylorCleared0055.evalControl L CompletedTaylorCleared0055.dispControl) O C.1 HV
  have H : ParametricMesh0230.Uniform (graph F) (atPoint F) a b := by
    intro j J
    obtain ⟨e,Q,W⟩ := FiniteTaylorJetFTC0230.uniform L j J
    exact ⟨e,Q,fun i I x u v w XW UW VW R => W i I x XW u v w UW.1 VW.2 R⟩
  have S := PrimitiveIncrement.supply B.1 A.1
  obtain ⟨C0,C1⟩ := ParametricMesh0230.complete (graph F) (atPoint F) H S (PrimitiveIncrement.below B.2 A.2)
  have DS : ∀ x, RationalDensity.Dense (graph F x) a b := by
    intro x t lo hi TL TR TT TH
    exact ⟨t,primeRead F x t,TL,TR,TT,TH,rfl⟩
  exact ⟨ParametricMesh0230.supply _ O C.1 HU HV DS E,C0,
    NamedGraph.trans S C1 (PrimitiveIncrement.congr (endpoint p q l k m O C HV L) (endpoint p q l k m O C HU L))⟩

/-- Finite differentiated Taylor integrals converge to the integral of
    the actual derivative. The precision-to-degree cutoff is uniform over
    the entire completed chart, including all strictly oriented endpoints. -/
theorem termwise (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) {j : Int} (J : 0<j) :
    ∃ d : Nat, ∀ m, d≤m → ∀ U V, Center a b U → Center a b V →
      (∃ r, Upper U r ∧ Lower V r) →
      Close j (truncation p q l k m a b X U V)
        (JointDerivativeMesh0225.jointRead p q l k a b X U V) := by
  have J2 := mulPos (positive 1) J
  have J4 := mulPos (positive 1) J2
  obtain ⟨d,D⟩ := UniformTaylorIncrement0230.increment p q l k O C (2*(2*j)) J4
  refine ⟨d,fun m M U V HU HV E => ?_⟩
  have L : ListControl a b (fun x _ => list p q l k (m+1) x) :=
    ControlledTaylorJetFTC0230.chartList p q l k m C
  obtain ⟨FS,FC,F⟩ := finite p q l k m O C HU HV L E
  obtain ⟨AS,AC,A⟩ := JointDerivativeMeshAgreement0225.complete p q l k O C HU HV E
  have H := D (m+1) (Nat.le_trans M (Nat.le_succ _)) U V HU HV
  obtain ⟨DS,DC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O C.1 HU
  obtain ⟨ES,EC⟩ := NamedBivariatePolynomial0030.completion CompletedTaylorCleared0055.dispControl O C.1 HV
  have US := (CompletedHornerArithmetic0055.completed DS DC _
    (CompletedJetWitness0055.available p q l k (m+1) C.2.1 O C.1 C.2.2.2.2.1)).1
  have VS := (CompletedHornerArithmetic0055.completed ES EC _
    (CompletedJetWitness0055.available p q l k (m+1) C.2.1 O C.1 C.2.2.2.2.1)).1
  have Q := PrimitiveIncrement.supply (completeValue p q l k O C HV).1 (completeValue p q l k O C HU).1
  exact NamedContinuity.join (PrimitiveIncrement.supply VS US)
    (NamedContinuity.close_of_agree F J2)
    (NamedContinuity.join Q H (NamedContinuity.reverse (NamedContinuity.close_of_agree A J4)))

/-- Independent mesh readings can also be compared through cofinal
    same-grid witnesses. No relation between grid size and jet degree
    is used in the rational comparison. -/
theorem termwiseFromGrids (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) {j : Int} (J : 0<j) :
    ∃ d : Nat, ∀ m, d≤m → ∀ U V, Center a b U → Center a b V →
      (∃ r, Upper U r ∧ Lower V r) →
      Close j (truncation p q l k m a b X U V)
        (JointDerivativeMesh0225.jointRead p q l k a b X U V) := by
  have J4 := mulPos (positive 1) (mulPos (positive 1) J)
  obtain ⟨d,D⟩ := DerivativeJetMeshNear0230.near p q l k C J4
  refine ⟨d,fun m M U V HU HV E => ?_⟩
  have L : ListControl a b (fun x _ => list p q l k (m+1) x) :=
    ControlledTaylorJetFTC0230.chartList p q l k m C
  obtain ⟨_,FC,_⟩ := finite p q l k m O C HU HV L E
  obtain ⟨AS,AC,_⟩ := JointDerivativeMeshAgreement0225.complete p q l k O C HU HV E
  apply CompletedSequenceGeometric0155.closeOfCofinal FC AC J
  intro i
  obtain ⟨w,W⟩ := AS i
  obtain ⟨x,u,v,WX,WU,WV,CX,CU,CV,UV,B⟩ := (JointDerivativeMesh0225.late p q l k).mp W
  obtain ⟨v',B',R⟩ := D m M x WX _ u v w WU WV B
  exact ⟨v',w,⟨i,Nat.le_refl _,x,u,v,WX,WU,WV,CX,CU,CV,UV,B'⟩,W,⟨R.2,R.1⟩⟩

theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (R : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, le a u ∧ CutAudit.lt u v ∧ le v b ∧ Center u v X ∧
       ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m → ∀ U V, Center u v U → Center u v V →
        (∃ r, Upper U r ∧ Lower V r) →
        Close j (truncation p q l k m u v X U V) (JointDerivativeMesh0225.jointRead p q l k u v X U V) := by
  obtain ⟨u,v,s,A,B,L,M,T,C⟩ := DerivativeSeriesChart0155.atRoot p q l k Q AB R K
  exact ⟨u,v,L,M,T,C.1,fun _ J => termwiseFromGrids p q l k (SignedOrderCore.weak M) C J⟩

#print axioms atRoot
#print axioms termwiseFromGrids
#print axioms termwise
#print axioms endpoint
#print axioms finite
end CoefficientPole.ParametricTaylorFTC0230
