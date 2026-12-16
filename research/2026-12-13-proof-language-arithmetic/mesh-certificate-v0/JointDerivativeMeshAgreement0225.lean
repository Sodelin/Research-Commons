import JointDerivativeMesh0225
import JointMeshTransfer0225
set_option autoImplicit false
namespace CoefficientPole.JointDerivativeMeshAgreement0225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Upper Lower)
open NamedGraph (Agree)
open NamedContinuity (Center)
open DerivativeSeriesChart0155 (Chart)
open JointDerivativeMesh0225 (jointRead supply)
open JointMeshTransfer0225 (difference Sound)
open WindowSlope (le)

theorem sound (p q : Row) (l k : Nat) (a b : Value) (X U V : Family) :
    Sound (jointRead p q l k a b X U V) p q l k a b X U V := by
  intro i w
  rintro ⟨x,u,v,WX,WU,WV,CX,CU,CV,_,R⟩
  exact ⟨x,u,v,WX,WU,WV,CX,CU,CV,R⟩

theorem result (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V) :
    Cauchy (jointRead p q l k a b X U V) ∧
      Agree (jointRead p q l k a b X U V) (difference p q l k a b X U V) :=
  JointMeshTransfer0225.result p q l k O C HU HV (sound p q l k a b X U V)

theorem complete (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (UV : ∃ r, Upper U r ∧ Lower V r) :
    Supply (jointRead p q l k a b X U V) ∧ Cauchy (jointRead p q l k a b X U V) ∧
      Agree (jointRead p q l k a b X U V) (difference p q l k a b X U V) :=
  ⟨supply p q l k O C.1 HU HV UV,result p q l k O C HU HV⟩

#print axioms result
#print axioms complete
end CoefficientPole.JointDerivativeMeshAgreement0225
