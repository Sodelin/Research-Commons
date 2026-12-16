import CompletedPrimitiveMeans0235
import JointDerivativeMeshAgreement0225
import CompletedSequenceGeometric0155
set_option autoImplicit false
namespace CoefficientPole.CompletedIntegralMeans0235
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late Upper Lower Sep lower_cutoff)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open MetricChart (Close)
open DerivativeSeriesChart0155 (Chart)
open CompletedOffCenterSecant0215 (value)
open AnchoredMean (Up)
open PrimitiveIncrement (difference)
open PrimitiveRate (formed)
open AdjacentSplice (Same same_trans)
open SymbolicResidual0015 (disp)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open RationalProgram (inv Away)
open SignedOrderCore (positive mulPos)
open JointDerivativeMesh0225 (jointRead)
local notation "M" => RealLinear.mul

private theorem upOfSeparate {U V : Family} (S : ∃ r, Upper U r ∧ Lower V r) : Up U V := by
  obtain ⟨r,UR,VR⟩ := S
  exact NamedPositiveWidth.cutoff UR VR

private theorem gapAway {u v : Value} {k : Int} (D : Sep k u v) : Away k (disp u v) := by
  apply Or.inl
  change u.d*v.d ≤ k*(v.v*u.d-u.v*v.d) at D
  change v.d*u.d ≤ k*(v.v*u.d+(-u.v)*v.d)
  rwa [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm v.d u.d]

private theorem recover (u v w : Value) (D : (disp u v).v≠0) :
    Same (WindowSlope.area u v (M w (inv (disp u v)))) w := by
  rw [TernarySecantControl0215.areaEq]
  exact same_trans (by simp [Same,RealLinear.mul,Int.mul_assoc])
    (CancelledHoleAudit2325.cancel_mul_inv (disp u v) w D)

/-- The independent primitive values can be replaced by their integral
    increment name before division by the same represented interval. -/
theorem meansAgree {U V F G W : Family} (US : Supply U) (VS : Supply V)
    (UC : Cauchy U) (VC : Cauchy V) (FS : Supply F) (GS : Supply G) (WS : Supply W)
    (FC : Cauchy F) (GC : Cauchy G) (WC : Cauchy W)
    (UV : Up U V) (E : Agree (difference G F) W) :
    Agree (formed U F V G) (formed U (constant (atom 0)) V W) := by
  have Z := BernsteinLocalMargin2140.rationalCenter (a:=atom 0) (b:=atom 0) (x:=atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  have FC0 := PrimitiveCut.cauchy FS GS UC VC FC GC UV
  have WC0 := PrimitiveCut.cauchy Z.1 WS UC VC Z.2.1 WC UV
  obtain ⟨k,K,d,D⟩ := UV
  have close (j : Int) (J : 0<j) : Close j (formed U F V G) (formed U (constant (atom 0)) V W) := by
    apply CompletedSequenceGeometric0155.closeOfCofinal FC0 WC0 J
    intro i
    have J4 := mulPos (positive 1) (mulPos (positive 1) J)
    obtain ⟨e,T⟩ := NamedContinuity.close_of_agree E (mulPos J4 K)
    let t := max i (max d e)
    have ti : i≤t := Nat.le_max_left ..
    have td : d≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
    have te : e≤t := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
    obtain ⟨u,U⟩ := US t
    obtain ⟨v,V⟩ := VS t
    obtain ⟨f,F0⟩ := FS t
    obtain ⟨g,G0⟩ := GS t
    obtain ⟨w,W0⟩ := WS t
    let a := add g (neg f)
    let h := disp u v
    have S := D u v (lower_cutoff td U) (lower_cutoff td V)
    have LT := RelationalTail.pos K S
    have H : h.v≠0 := by
      have P : 0<h.v := by
        change 0<v.v*u.d+(-u.v)*v.d
        rw [Int.neg_mul,←Int.sub_eq_add_neg]
        exact Int.sub_pos_of_lt LT
      exact Int.ne_of_gt P
    have D0 : Late (difference G F) e a := PrimitiveIncrement.late.mpr
      ⟨g,f,lower_cutoff te G0,lower_cutoff te F0,rfl⟩
    have near := RateContinuity.pull J4 (RealLinear.slope a w (inv h))
      (RationalProgram.inv_box K (gapAway S)) (T a w D0 (lower_cutoff te W0))
    have WZ : Same w (add w (neg (atom 0))) := by simp [Same,add,AdjacentSplice.plus,neg,atom]
    exact ⟨M a (inv h),M w (inv h),PrimitiveRate.late.mpr
      ⟨u,f,v,g,lower_cutoff ti U,lower_cutoff ti F0,lower_cutoff ti V,lower_cutoff ti G0,LT,recover u v a H⟩,
      PrimitiveRate.late.mpr ⟨u,atom 0,v,w,lower_cutoff ti U,⟨i,Nat.le_refl _,rfl⟩,
        lower_cutoff ti V,lower_cutoff ti W0,LT,same_trans (recover u v w H) WZ⟩,near⟩
  constructor <;> intro j J <;> obtain ⟨i,I⟩ := close j J
  · exact ⟨i,fun x y X Y => (I x y X Y).2⟩
  · exact ⟨i,fun x y X Y => (I y x Y X).1⟩

def integralMean (p q : Row) (l k : Nat) (a b : Value) (X U V : Family) :=
  formed (NamedJointQuotient.pin a b U) (constant (atom 0))
    (NamedJointQuotient.pin a b V) (jointRead p q l k a b X U V)

theorem bridge (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (HU : Center a b U) (HV : Center a b V) (Sep : ∃ r, Upper U r ∧ Lower V r) :
    Supply (integralMean p q l k a b X U V) ∧ Cauchy (integralMean p q l k a b X U V) ∧
    Agree (CompletedPrimitiveMeans0235.mean p q l k a b X U V) (integralMean p q l k a b X U V) := by
  obtain ⟨FS,FC⟩ := CompletedOffCenterSecant0215.completeValue p q l k O C HU
  obtain ⟨GS,GC⟩ := CompletedOffCenterSecant0215.completeValue p q l k O C HV
  obtain ⟨WS,WC,WE⟩ := JointDerivativeMeshAgreement0225.complete p q l k O C HU HV Sep
  have US := NamedJointQuotient.supply O HU
  have VS := NamedJointQuotient.supply O HV
  have UA := NamedJointQuotient.agreement (a:=a) (b:=b) HU.1 HU.2.1
  have VA := NamedJointQuotient.agreement (a:=a) (b:=b) HV.1 HV.2.1
  have UC := (NamedGraph.trans HU.1 ⟨UA.2,UA.1⟩ UA).1
  have VC := (NamedGraph.trans HV.1 ⟨VA.2,VA.1⟩ VA).1
  obtain ⟨r,UR,VR⟩ := Sep
  have S := upOfSeparate ⟨r,((FixedSorted.both HU.1 US UA r).2).mp UR,
    ((FixedSorted.both HV.1 VS VA r).1).mp VR⟩
  have Z := BernsteinLocalMargin2140.rationalCenter (a:=atom 0) (b:=atom 0) (x:=atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  exact ⟨PrimitiveRate.supply US Z.1 VS WS S,PrimitiveCut.cauchy Z.1 WS UC VC Z.2.1 WC S,
    meansAgree US VS UC VC FS GS WS FC GC WC S ⟨WE.2,WE.1⟩⟩

/-- Forward FTC for the supplied moving-center integral: its normalized
    local increments approach the identified quotient-rule derivative. -/
theorem forward (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y)
    {j : Int} (J : 0<j) :
    ∃ d : Int, 0<d ∧ ∀ U V, Center a b U → Center a b V → Close d Y U → Close d Y V →
      (∃ r, Upper U r ∧ Lower V r) →
      Close j (CompletedActualDerivative0200.name p q l k a b X Y) (integralMean p q l k a b X U V) := by
  have J2 := mulPos (positive 1) J
  obtain ⟨d,D,T⟩ := CompletedPrimitiveMeans0235.approaches p q l k O C HY J2
  refine ⟨d,D,fun U V HU HV YU YV S => ?_⟩
  have A := CompletedPrimitiveMeans0235.bridge p q l k O C HU HV S
  obtain ⟨_,_,B⟩ := bridge p q l k O C HU HV S
  exact NamedContinuity.join A.1 (T U V HU HV YU YV S) (NamedContinuity.close_of_agree B J2)


theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (R : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∀ Y, Center u v Y → ∀ j : Int, 0<j →
        ∃ d : Int, 0<d ∧ ∀ U V, Center u v U → Center u v V → Close d Y U → Close d Y V →
          (∃ r, Upper U r ∧ Lower V r) →
          Supply (integralMean p q l k u v X U V) ∧ Cauchy (integralMean p q l k u v X U V) ∧
          Close j (CompletedActualDerivative0200.name p q l k u v X Y) (integralMean p q l k u v X U V) := by
  obtain ⟨u,v,s,P,N,A,B,C,D⟩ := DerivativeSeriesChart0155.atRoot p q l k Q AB R K
  have O := SignedOrderCore.weak B
  refine ⟨u,v,A,B,C,D.1,fun Y HY j J => ?_⟩
  obtain ⟨d,DP,T⟩ := forward p q l k O D HY J
  refine ⟨d,DP,fun U V HU HV CU CV S => ?_⟩
  obtain ⟨US,UC,_⟩ := bridge p q l k O D HU HV S
  exact ⟨US,UC,T U V HU HV CU CV S⟩

#print axioms meansAgree
#print axioms bridge
#print axioms forward
#print axioms atRoot
end CoefficientPole.CompletedIntegralMeans0235
