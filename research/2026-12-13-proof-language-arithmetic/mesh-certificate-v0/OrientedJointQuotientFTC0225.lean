import JointDerivativeMeshAgreement0225
import CompletedQuotientEndpointRecode0225
set_option autoImplicit false
namespace CoefficientPole.OrientedJointQuotientFTC0225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedContinuity (Center)
open NamedGraph (Agree constant)
open DerivativeSeriesChart0155 (Chart)
open CompletedOffCenterSecant0215 (value completeValue)
open JointDerivativeMesh0225 (jointRead)
open MovingWindow (atom)

inductive Orientation (U V : Family) : Type where
  | forward : (∃ r, Upper U r ∧ Lower V r) → Orientation U V
  | backward : (∃ r, Upper V r ∧ Lower U r) → Orientation U V
  | zero : Agree U V → Orientation U V

def read (p q : Row) (l k : Nat) (a b : Value) (X : Family) {U V : Family}
    (D : Orientation U V) : Family :=
  match D with
  | .forward _ => jointRead p q l k a b X U V
  | .backward _ => OrientedCut.reverse (jointRead p q l k a b X V U)
  | .zero _ => constant (atom 0)

/-- Direction is a supplied comparison certificate, not a new choice
    of sample points. The zero case only requires agreement of names. -/
theorem ftc (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (HU : Center a b U) (HV : Center a b V) (D : Orientation U V) :
    let I := read p q l k a b X D
    Supply I ∧ Cauchy I ∧
      Agree I (PrimitiveIncrement.difference (value p q l k a b X V) (value p q l k a b X U)) := by
  cases D with
  | forward S =>
    exact ⟨JointDerivativeMesh0225.supply p q l k O C.1 HU HV S,
      JointDerivativeMeshAgreement0225.result p q l k O C HU HV⟩
  | backward S =>
    obtain ⟨I,E⟩ := JointDerivativeMeshAgreement0225.result p q l k O C HV HU
    obtain ⟨US,UC⟩ := completeValue p q l k O C HU
    obtain ⟨VS,VC⟩ := completeValue p q l k O C HV
    exact ⟨OrientedCut.supply (JointDerivativeMesh0225.supply p q l k O C.1 HV HU S),
      OrientedCut.cauchy I,OrientedCompletedIncrement0225.reverseIntegral US VS UC VC E⟩
  | zero E =>
    let z := atom 0
    have Z := BernsteinLocalMargin2140.rationalCenter (a:=z) (b:=z) (x:=z)
      ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
    exact ⟨Z.1,Z.2.1,CompletedQuotientEndpointRecode0225.zero p q l k O C HU HV E⟩

theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ a' b', WindowSlope.le a a' ∧ CutAudit.lt a' b' ∧ WindowSlope.le b' b ∧ Center a' b' X ∧
      ∀ U V, Center a' b' U → Center a' b' V → ∀ d : Orientation U V,
      let I := read p q l k a' b' X d
      Supply I ∧ Cauchy I ∧
        Agree I (PrimitiveIncrement.difference (value p q l k a' b' X V) (value p q l k a' b' X U)) := by
  obtain ⟨u,v,s,A,B,L,M,R,C⟩ := DerivativeSeriesChart0155.atRoot p q l k Q AB D K
  exact ⟨u,v,L,M,R,C.1,fun _ _ HU HV d => ftc p q l k (SignedOrderCore.weak M) C HU HV d⟩

#print axioms atRoot
#print axioms ftc
end CoefficientPole.OrientedJointQuotientFTC0225
