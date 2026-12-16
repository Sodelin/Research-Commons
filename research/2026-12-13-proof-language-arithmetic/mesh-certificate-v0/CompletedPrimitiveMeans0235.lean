import CompletedOffCenterSecant0215
import CompletedDisplacementMargin0115
import PrimitiveCut
import CofinalSameAgreement0215
set_option autoImplicit false
namespace CoefficientPole.CompletedPrimitiveMeans0235
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late Upper Lower lower_cutoff)
open NamedContinuity (Center clip)
open NamedGraph (Agree constant)
open MetricChart (Close)
open DerivativeSeriesChart0155 (Chart)
open CompletedOffCenterSecant0215 (value slope completeValue)
open PrimitiveRate (formed)
open AnchoredMean (Up)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariateGuard0030 (quotient)
open SignedOrderCore (positive mulPos oneRep)

def mean (p q : Row) (l k : Nat) (a b : Value) (X U V : Family) :=
  formed (NamedJointQuotient.pin a b U) (value p q l k a b X U)
    (NamedJointQuotient.pin a b V) (value p q l k a b X V)

private theorem upOfSeparate {U V : Family} (S : ∃ r, Upper U r ∧ Lower V r) : Up U V := by
  obtain ⟨r,⟨i,I,n,T⟩,⟨j,J,m,H⟩⟩ := S
  refine ⟨i,I,max n m,fun u v U V => ?_⟩
  exact NamedPositiveWidth.widen I (T u (lower_cutoff (Nat.le_max_left ..) U))
    (RelationalTail.pos J (H v (lower_cutoff (Nat.le_max_right ..) V)))

/-- The actual divided increment allows independently chosen endpoint
    values. On separated completed endpoints it nevertheless agrees with
    the certified joint, division-free secant. -/
theorem bridge (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (HU : Center a b U) (HV : Center a b V)
    (S : ∃ r, Upper U r ∧ Lower V r) :
    Supply (mean p q l k a b X U V) ∧ Cauchy (mean p q l k a b X U V) ∧
    Agree (mean p q l k a b X U V) (slope p q l k a b X U V) := by
  obtain ⟨AS,AC⟩ := completeValue p q l k O C HU
  obtain ⟨BS,BC⟩ := completeValue p q l k O C HV
  have US := NamedJointQuotient.supply O HU
  have VS := NamedJointQuotient.supply O HV
  have UA := NamedJointQuotient.agreement (a:=a) (b:=b) HU.1 HU.2.1
  have VA := NamedJointQuotient.agreement (a:=a) (b:=b) HV.1 HV.2.1
  have UC := (NamedGraph.trans HU.1 ⟨UA.2,UA.1⟩ UA).1
  have VC := (NamedGraph.trans HV.1 ⟨VA.2,VA.1⟩ VA).1
  have S' : ∃ r, Upper (NamedJointQuotient.pin a b U) r ∧ Lower (NamedJointQuotient.pin a b V) r := by
    obtain ⟨r,UR,VR⟩ := S
    exact ⟨r,((FixedSorted.both HU.1 US UA r).2).mp UR,((FixedSorted.both HV.1 VS VA r).1).mp VR⟩
  have K := upOfSeparate S'
  have T := PrimitiveCut.cauchy AS BS UC VC AC BC K
  refine ⟨PrimitiveRate.supply US AS VS BS K,T,
    CofinalSameAgreement0215.agree T (CompletedOffCenterSecant0215.complete p q l k O C HU HV).2 ?_⟩
  obtain ⟨r,H1,H2⟩ := S
  obtain ⟨k0,m,K,MP,E⟩ := CompletedDisplacementMargin0115.positiveReadings HU.1 HV.1 H1 H2
  obtain ⟨n,N⟩ := oneRep MP
  change m=Int.ofNat n+1 at N
  intro i
  let t := max i n
  have IT : i≤t := Nat.le_max_left ..
  have NT : n≤t := Nat.le_max_right ..
  obtain ⟨x,XL,XU,CX⟩ := NamedContinuity.approximate O C.1 (positive t)
  obtain ⟨u,UL,UU,CU⟩ := NamedContinuity.approximate O HU (positive t)
  obtain ⟨v,VL,VU,CV⟩ := NamedContinuity.approximate O HV (positive t)
  have H : m≤Int.ofNat t+1 := N ▸ Int.add_le_add_right (Int.ofNat_le.mpr NT) _
  have LT := RelationalTail.pos K (E u v (clip MP H CU) (clip MP H CV))
  let z := OffCenterQuotientSecant0200.read p q l k x u v
  refine ⟨z,z,PrimitiveRate.late.mpr ⟨u,_,v,_,⟨t,IT,u,⟨UL,UU⟩,CU,rfl⟩,?_,⟨t,IT,v,⟨VL,VU⟩,CV,rfl⟩,?_,LT,
    TernarySecantGuard0215.exactFromChart p q l k C x u v ⟨XL,XU⟩ ⟨UL,UU⟩ ⟨VL,VU⟩⟩,
    ⟨t,IT,x,u,v,⟨XL,XU⟩,⟨UL,UU⟩,⟨VL,VU⟩,CX,CU,CV,rfl⟩,rfl⟩
  · exact ⟨t,IT,x,u,⟨XL,XU⟩,⟨UL,UU⟩,CX,CU,rfl⟩
  · exact ⟨t,IT,x,v,⟨XL,XU⟩,⟨VL,VU⟩,CX,CV,rfl⟩

theorem approaches (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y)
    {j : Int} (J : 0<j) :
    ∃ d : Int, 0<d ∧ ∀ U V, Center a b U → Center a b V → Close d Y U → Close d Y V →
      (∃ r, Upper U r ∧ Lower V r) →
      Close j (CompletedActualDerivative0200.name p q l k a b X Y) (mean p q l k a b X U V) := by
  have J2 := mulPos (positive 1) J
  obtain ⟨d,D,T⟩ := CompletedOffCenterSecant0215.approaches p q l k O C HY J2
  refine ⟨d,D,fun U V HU HV YU YV S => ?_⟩
  have B := (bridge p q l k O C HU HV S).2.2
  exact NamedContinuity.join (CompletedOffCenterSecant0215.complete p q l k O C HU HV).1
    (T U V HU HV YU YV) (NamedContinuity.close_of_agree ⟨B.2,B.1⟩ J2)

#print axioms bridge
#print axioms approaches
end CoefficientPole.CompletedPrimitiveMeans0235
