import ActualQuotientMeshMean0250
import JointNormalizedMeans0250
import OrientedValueCocycle0250
import TubeUniqueness
set_option autoImplicit false
namespace CoefficientPole.CompletedQuotientForward0250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Upper Lower Supply Cauchy lower_cutoff)
open NamedContinuity (Center clip join)
open NamedGraph (constant)
open MetricChart (Close)
open DerivativeSeriesChart0155 (Chart)
open CompletedOffCenterSecant0215 (value)
open CompletedQuotientMesh0245 (actual)
open JointNormalizedMeans0250 (readings divided)
open ValueJetMeshComparison0245 (actualGraph)
open WindowSlope (le)
open SignedOrderCore (positive mulPos oneRep)
open OrientedJointQuotientFTC0225 (Orientation)
open OrientedValueIntegral0250 (read ready)
open PrimitiveIncrement (difference)

theorem localClose (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (HY : Center a b Y) {j : Int} (J : 0 < j) :
    ∃ r : Int, 0 < r ∧ ∀ U V, Supply U → Supply V → Close r Y U → Close r Y V →
      Close j (readings (actualGraph p q l k) a b X U V) (value p q l k a b X Y) := by
  obtain ⟨m,M,t,T⟩ := ActualQuotientMeshMean0250.localMean p q l k C HY J
  have R := mulPos (positive 1) M
  obtain ⟨n,N⟩ := oneRep R
  change 2*m=Int.ofNat n+1 at N
  refine ⟨2*m,R,fun U V SU SV YU YV => ⟨max n t,?_⟩⟩
  rintro _ w ⟨i,I,x,u,v,z,WX,WU,WV,CX,CU,CV,UV,B,rfl⟩ W
  have L : 2*m ≤ Int.ofNat i+1 := N ▸ Int.add_le_add_right
    (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_max_left n t) I)) _
  have M2 : m ≤ 2*m := by omega
  exact T x WX (clip M (Int.le_trans M2 L) CX) _ (Int.le_trans M2 L) u v z w UV
    (join SU YU (clip R L CU)) (join SV YV (clip R L CV)) B
    (lower_cutoff (Nat.le_max_right n t) W)

theorem forward (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y) {j : Int} (J : 0 < j) :
    ∃ r : Int, 0 < r ∧ ∀ U V, Center a b U → Center a b V → Close r Y U → Close r Y V →
      (∃ w, Upper U w ∧ Lower V w) →
      Close j (divided U V (actual p q l k a b X U V)) (value p q l k a b X Y) := by
  have J2 := mulPos (positive 1) J
  obtain ⟨r,R,L⟩ := localClose p q l k C HY J2
  refine ⟨r,R,fun U V HU HV YU YV E => ?_⟩
  obtain ⟨IS,IC,_⟩ := CompletedQuotientMesh0245.complete p q l k O C HU HV E
  obtain ⟨S,_,G⟩ := JointNormalizedMeans0250.agrees O HU HV E IS IC
  exact join S (NamedContinuity.close_of_agree ⟨G.2,G.1⟩ J2) (L U V HU.1 HV.1 YU YV)

/-- The two primitive readings may be independent names and the lower
    anchor may occur on either side, or agree with either endpoint. -/
theorem anchored (p q : Row) (l k : Nat) {a b : Value} {X A Y : Family} {s P N : Int}
    (O : le a b) (C : Chart p q l k a b X s P N) (HA : Center a b A)
    (HY : Center a b Y) {j : Int} (J : 0 < j) :
    ∃ r : Int, 0 < r ∧ ∀ U V, Center a b U → Center a b V → Close r Y U → Close r Y V →
      (∀ d : Orientation A U, ∀ e : Orientation A V, ∀ h : ∃ w, Upper U w ∧ Lower V w,
      let IU := read p q l k a b X d
      let IV := read p q l k a b X e
      let I := actual p q l k a b X U V
      Close j (PrimitiveRate.formed U IU V IV) (value p q l k a b X Y)) := by
  have J2 := mulPos (positive 1) J
  obtain ⟨r,R,L⟩ := forward p q l k O C HY J2
  refine ⟨r,R,fun U V HU HV YU YV d e h => ?_⟩
  have RU := ready p q l k O C HA HU d
  have RV := ready p q l k O C HA HV e
  have RI := ready p q l k O C HU HV (.forward h)
  have T := (OrientedValueCocycle0250.seam p q l k O C HA HU HV d (.forward h) e).2
  have G := TubeSlope.subtract RU RI RV (fun t => (T t).1)
  obtain ⟨w,UW,WV⟩ := h
  have E := NamedPositiveWidth.cutoff UW WV
  have Z := BernsteinLocalMargin2140.rationalCenter (a:=MovingWindow.atom 0)
    (b:=MovingWindow.atom 0) (x:=MovingWindow.atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩
  have B := CompletedIntegralMeans0235.meansAgree HU.1 HV.1 HU.2.1 HV.2.1
    RU.1 RV.1 RI.1 RU.2 RV.2 RI.2 E G
  exact join (PrimitiveRate.supply HU.1 Z.1 HV.1 RI.1 E)
    (NamedContinuity.close_of_agree B J2) (L U V HU HV YU YV ⟨w,UW,WV⟩)

#print axioms localClose
#print axioms forward
#print axioms anchored
end CoefficientPole.CompletedQuotientForward0250
