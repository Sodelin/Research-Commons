import JointDerivativeMeshAgreement0225
import JointDerivativeMesh0225
import RealWindow
set_option autoImplicit false
namespace CoefficientPole.HostedJointDerivativeMesh0225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply)
open NamedContinuity (Center)
open SignedOrderCore (weak)
open CutAudit (lt)
open CutHost (Point)
open RealWindow (Span)
open RealGrid (guess)
open JointDerivativeMesh0225 (jointRead)

theorem centersOfSpan {a b : Value} {U V : Point} (K : Span a b U V) :
    Center a b (guess U) ∧ Center a b (guess V) := by
  obtain ⟨L,⟨w,WU,WV⟩,R⟩ := K
  have cut (v : Value) (E : lt b v) : U.U v := by
    have H : WindowSlope.le w b := Int.le_of_not_gt (fun T => V.core.apart w WV (R w T))
    exact CutAudit.up U.core
      (weak (Int.lt_of_not_ge (fun T => Int.not_le_of_gt E (Spike.Stack.transV T H)))) WU
  have cut' (v : Value) (E : lt v a) : V.L v := by
    have H : WindowSlope.le a w := Int.le_of_not_gt (fun T => U.core.apart w (L w T) WU)
    exact CutAudit.down V.core
      (weak (Int.lt_of_not_ge (fun T => Int.not_le_of_gt E (Spike.Stack.transV H T)))) WV
  exact ⟨⟨(RealGrid.ready U).1,(RealGrid.ready U).2,fun v H => RealGrid.lower (L v H),fun v H => RealGrid.upper (cut v H)⟩,
    ⟨(RealGrid.ready V).1,(RealGrid.ready V).2,fun v H => RealGrid.lower (cut' v H),fun v H => RealGrid.upper (R v H)⟩⟩

theorem supplyOfSpan (p q : Row) (l k : Nat) {a b : Value} {X : Family} {U V : Point}
    (O : WindowSlope.le a b) (HX : Center a b X) (K : Span a b U V) :
    Supply (jointRead p q l k a b X (guess U) (guess V)) := by
  obtain ⟨HU,HV⟩ := centersOfSpan K
  obtain ⟨r,UR,VR⟩ := K.2.1
  exact JointDerivativeMesh0225.supply p q l k O HX HU HV ⟨r,RealGrid.upper UR,RealGrid.lower VR⟩


open RelationalTail (Cauchy)
open NamedGraph (Agree)
open DerivativeSeriesChart0155 (Chart)
open CompletedOffCenterSecant0215 (value)

/-- Hosted represented endpoints for the joint, moving-center mesh. No
    equality to fixed-graph readings is asserted for non-rational centers. -/
theorem complete (p q : Row) (l k : Nat) {a b : Value} {X : Family} {U V : Point} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N) (K : Span a b U V) :
    Supply (jointRead p q l k a b X (guess U) (guess V)) ∧
    Cauchy (jointRead p q l k a b X (guess U) (guess V)) ∧
    Agree (jointRead p q l k a b X (guess U) (guess V))
      (PrimitiveIncrement.difference (value p q l k a b X (guess V)) (value p q l k a b X (guess U))) := by
  obtain ⟨HU,HV⟩ := centersOfSpan K
  obtain ⟨r,UR,VR⟩ := K.2.1
  exact JointDerivativeMeshAgreement0225.complete p q l k O C HU HV ⟨r,RealGrid.upper UR,RealGrid.lower VR⟩

theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : lt a b) {X : Family}
    (R : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∀ U V, Span u v U V →
        Supply (jointRead p q l k u v X (guess U) (guess V)) ∧
        Cauchy (jointRead p q l k u v X (guess U) (guess V)) ∧
        Agree (jointRead p q l k u v X (guess U) (guess V))
          (PrimitiveIncrement.difference (value p q l k u v X (guess V)) (value p q l k u v X (guess U))) := by
  obtain ⟨u,v,s,P,N,A,B,C,D⟩ := DerivativeSeriesChart0155.atRoot p q l k Q AB R K
  exact ⟨u,v,A,B,C,D.1,fun _ _ S => complete p q l k (weak B) D S⟩

#print axioms centersOfSpan
#print axioms supplyOfSpan
#print axioms complete
#print axioms atRoot
end CoefficientPole.HostedJointDerivativeMesh0225
