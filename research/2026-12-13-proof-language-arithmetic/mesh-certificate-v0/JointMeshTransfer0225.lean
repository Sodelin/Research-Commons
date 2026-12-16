import CofinalMeshAgreement0225
import UniformRationalMesh0225
set_option autoImplicit false
namespace CoefficientPole.JointMeshTransfer0225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open DerivativeSeriesChart0155 (Chart)
open WindowOscillation (InWindow)
open WindowSlope (le)
open MetricChart (Close)
open MovingWindow (Near)
open FreeSeam (Block)
open RationalDerivativeFTC0220 (graph)
open CompletedOffCenterSecant0215 (value completeValue)
open SignedOrderCore (oneRep)

def difference (p q : Row) (l k : Nat) (a b : Value) (X U V : Family) : Family :=
  PrimitiveIncrement.difference (value p q l k a b X V) (value p q l k a b X U)

/-- Allowed input families need only have a faithful reading at their own
    stage. Positivity/orientation is enforced inside the supplied Block. -/
def Sound (F : Family) (p q : Row) (l k : Nat) (a b : Value) (X U V : Family) : Prop :=
  ∀ i w, F i w → ∃ x u v, InWindow x a b ∧ InWindow u a b ∧ InWindow v a b ∧
    Close (Int.ofNat i+1) X (constant x) ∧ Close (Int.ofNat i+1) U (constant u) ∧
    Close (Int.ofNat i+1) V (constant v) ∧ Block (graph p q l k x) a b (Int.ofNat i+1) u v w

/-- Late source readings use one joint center and endpoint triple;
    the target below is the difference of independent value families. -/
theorem tracks (p q : Row) (l k : Nat) {a b : Value} {X U V F : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (H : Sound F p q l k a b X U V) :
    CofinalMeshAgreement0225.Tracks F (difference p q l k a b X U V) := by
  intro j J
  obtain ⟨e,E,T⟩ := UniformRationalMesh0225.uniform p q l k C J
  obtain ⟨n,K⟩ := oneRep E
  change e=Int.ofNat n+1 at K
  refine ⟨n,fun i NI w W => ?_⟩
  obtain ⟨d,ID,W⟩ := W
  obtain ⟨x,u,v,WX,WU,WV,CX,CU,CV,B⟩ := H d w W
  have D : e≤Int.ofNat d+1 := K ▸ Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_trans NI ID)) _
  let qw := UniformRationalMesh0225.increment p q l k x u v
  have L (Y : Family) (y : Value) (WY : InWindow y a b) (CY : Close (Int.ofNat d+1) Y (constant y)) :
      Late (value p q l k a b X Y) i (NamedBivariateGuard0030.quotient
        (NamedLeadingBivariate0010.suffix p l) (NamedLeadingBivariate0010.suffix q k) x y) :=
    ⟨d,ID,x,y,WX,WY,CX,CY,rfl⟩
  exact ⟨qw,PrimitiveIncrement.late.mpr ⟨_,_, L V v WV CV,L U u WU CU,rfl⟩,T _ D x WX u v w WU.1 WV.2 B⟩

theorem result (p q : Row) (l k : Nat) {a b : Value} {X U V F : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HU : Center a b U) (HV : Center a b V)
    (H : Sound F p q l k a b X U V) :
    Cauchy F ∧ Agree F (difference p q l k a b X U V) := by
  obtain ⟨US,UC⟩ := completeValue p q l k O C HU
  obtain ⟨VS,VC⟩ := completeValue p q l k O C HV
  have SG := PrimitiveIncrement.supply VS US
  have CG := PrimitiveIncrement.below VC UC
  have T := tracks p q l k C H
  exact ⟨CofinalMeshAgreement0225.cauchy SG CG T,CofinalMeshAgreement0225.agree CG T⟩

#print axioms tracks
#print axioms result
end CoefficientPole.JointMeshTransfer0225
