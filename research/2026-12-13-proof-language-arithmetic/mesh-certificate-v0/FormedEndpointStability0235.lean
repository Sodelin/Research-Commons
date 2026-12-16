import CompletedIntegralMeans0235
set_option autoImplicit false
namespace CoefficientPole.FormedEndpointStability0235
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Late Sep lower_cutoff)
open NamedGraph (Agree)
open MetricChart (Close)
open PrimitiveRate (formed)
open PrimitiveIncrement (difference)
open AnchoredMean (Up)
open NamedContinuity (close_of_agree)
open AdjacentSplice (Same same_trans)
open SymbolicResidual0015 (disp)
open MovingWindow (atom)
open RationalProgram (Away inv)
open EndpointMotion (add)
open OrientedCut (neg)
open FiniteIntervalBounds (Bounded)
open SquarefreeGuardTransfer (mag)
open SignedOrderCore (positive mulPos)
local notation "M" => RealLinear.mul

private theorem gapAway {u v : Value} {k : Int} (D : Sep k u v) : Away k (disp u v) := by
  apply Or.inl
  change u.d*v.d ≤ k*(v.v*u.d-u.v*v.d) at D
  change v.d*u.d ≤ k*(v.v*u.d+(-u.v)*v.d)
  rwa [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm v.d u.d]

private theorem gapNonzero {u v : Value} (L : CutAudit.lt u v) : (disp u v).v≠0 := by
  have P : 0<(disp u v).v := by
    change 0<v.v*u.d+(-u.v)*v.d
    rw [Int.neg_mul,←Int.sub_eq_add_neg]
    exact Int.sub_pos_of_lt L
  exact Int.ne_of_gt P

private theorem recover (u v w : Value) (D : (disp u v).v≠0) :
    Same (WindowSlope.area u v (M w (inv (disp u v)))) w := by
  rw [TernarySecantControl0215.areaEq]
  exact same_trans (by simp [Same,RealLinear.mul,Int.mul_assoc])
    (CancelledHoleAudit2325.cancel_mul_inv (disp u v) w D)

private theorem box {v : Value} {n : Int} (H : mag v.v≤n*v.d) : Bounded n v := by
  have A := Int.le_natAbs (a:=v.v)
  have B := Int.le_natAbs (a:= -v.v)
  rw [Int.natAbs_neg] at B
  change v.v≤mag v.v at A
  change -v.v≤mag v.v at B
  have C := Int.neg_le_neg (Int.le_trans B H)
  rw [Int.neg_neg] at C
  exact RationalProgram.box.mpr ⟨C,Int.le_trans A H⟩

/-- Changing the endpoint representation does not change the divided
    increment, as long as both presentations are positively separated. -/
theorem endpoints {U V U' V' F G : Family}
    (US : Supply U) (VS : Supply V) (UC : Cauchy U) (VC : Cauchy V)
    (U'S : Supply U') (V'S : Supply V') (U'C : Cauchy U') (V'C : Cauchy V')
    (FS : Supply F) (GS : Supply G) (FC : Cauchy F) (GC : Cauchy G)
    (UV : Up U V) (U'V' : Up U' V') (E : Agree U U') (H : Agree V V') :
    Agree (formed U F V G) (formed U' F V' G) := by
  have A0 := PrimitiveCut.cauchy FS GS UC VC FC GC UV
  have B0 := PrimitiveCut.cauchy FS GS U'C V'C FC GC U'V'
  obtain ⟨k,K,i,I⟩ := UV
  obtain ⟨l,L,t,T⟩ := U'V'
  have DS := PrimitiveIncrement.supply GS FS
  obtain ⟨m,k0,B⟩ := EscapingNoCompletion2335.cauchyBound DS (PrimitiveIncrement.below GC FC)
  obtain ⟨w,W⟩ := DS k0
  have M0 : 0≤m := by
    apply Int.le_of_mul_le_mul_right _ w.pos
    rw [Int.zero_mul]
    exact Int.le_trans (Int.ofNat_zero_le _) (B w W)
  let c := m+1
  have CP : 0<c := Int.add_pos_of_nonneg_of_pos M0 (positive 0)
  let q := max k l
  have KQ := Int.le_max_left k l
  have LQ := Int.le_max_right k l
  have QP := Int.lt_of_lt_of_le K KQ
  have GA {u v : Value} (S : Sep k u v) : Away q (disp u v) := by
    have A := (SquarefreeGuardTransfer.away_mag K).mp (gapAway S)
    exact (SquarefreeGuardTransfer.away_mag QP).mpr (Int.le_trans A
      (Int.mul_le_mul_of_nonneg_right KQ (Int.ofNat_zero_le _)))
  have GB {u v : Value} (S : Sep l u v) : Away q (disp u v) := by
    have A := (SquarefreeGuardTransfer.away_mag L).mp (gapAway S)
    exact (SquarefreeGuardTransfer.away_mag QP).mpr (Int.le_trans A
      (Int.mul_le_mul_of_nonneg_right LQ (Int.ofNat_zero_le _)))
  have step (j : Int) (J : 0<j) : Close j (formed U F V G) (formed U' F V' G) := by
    apply CompletedSequenceGeometric0155.closeOfCofinal A0 B0 J
    have J4 := mulPos (positive 1) (mulPos (positive 1) J)
    let r := ((2*(2*j))*c)*(q*q)
    have RP : 0<r := mulPos (mulPos J4 CP) (mulPos QP QP)
    have R2 := mulPos (positive 1) RP
    obtain ⟨u0,HU⟩ := close_of_agree E R2
    obtain ⟨v0,HV⟩ := close_of_agree H R2
    intro f0
    let n := f0+i+t+k0+u0+v0
    have fi : f0≤n := by dsimp [n]; omega
    have ii : i≤n := by dsimp [n]; omega
    have ti : t≤n := by dsimp [n]; omega
    have bi : k0≤n := by dsimp [n]; omega
    have ui : u0≤n := by dsimp [n]; omega
    have vi : v0≤n := by dsimp [n]; omega
    obtain ⟨u,U0⟩ := US n
    obtain ⟨v,V0⟩ := VS n
    obtain ⟨u',U1⟩ := U'S n
    obtain ⟨v',V1⟩ := V'S n
    obtain ⟨f,F0⟩ := FS n
    obtain ⟨g,G0⟩ := GS n
    let d := add g (neg f)
    have GD : Late (difference G F) k0 d :=
      PrimitiveIncrement.late.mpr ⟨g,f,lower_cutoff bi G0,lower_cutoff bi F0,rfl⟩
    have DB : Bounded c d := box (Int.le_trans (B _ GD)
      (Int.mul_le_mul_of_nonneg_right (show m≤c by dsimp [c]; omega) (Int.le_of_lt d.pos)))
    have W := I u v (lower_cutoff ii U0) (lower_cutoff ii V0)
    have W' := T u' v' (lower_cutoff ti U1) (lower_cutoff ti V1)
    have NU := HU u u' (lower_cutoff ui U0) (lower_cutoff ui U1)
    have NV := HV v v' (lower_cutoff vi V0) (lower_cutoff vi V1)
    have ND : MovingWindow.Near r (disp u v) (disp u' v') :=
      ⟨CircleCompletion.joinNear NV.1 (fun E => NU.2 (OrientedCut.reflected.mp E)),
       CircleCompletion.joinNear NV.2 (fun E => NU.1 (OrientedCut.reflected.mp E))⟩
    have NI := RationalProgram.inv_near QP (GA W) (GB W') ND
    have N := RateContinuity.pull J4
      (RealLinear.slope (inv (disp u v)) (inv (disp u' v')) d) DB NI
    have comm (x y : Value) : M x y = M y x := by
      cases x; cases y
      simp only [RealLinear.mul,Int.mul_comm]
    rw [comm (inv (disp u v)) d,comm (inv (disp u' v')) d] at N
    have A := RelationalTail.pos K W
    have B := RelationalTail.pos L W'
    exact ⟨M d (inv (disp u v)),M d (inv (disp u' v')),
      PrimitiveRate.late.mpr ⟨u,f,v,g,lower_cutoff fi U0,lower_cutoff fi F0,lower_cutoff fi V0,
        lower_cutoff fi G0,A,recover u v d (gapNonzero A)⟩,
      PrimitiveRate.late.mpr ⟨u',f,v',g,lower_cutoff fi U1,lower_cutoff fi F0,lower_cutoff fi V1,
        lower_cutoff fi G0,B,recover u' v' d (gapNonzero B)⟩,N⟩
  constructor <;> intro j J <;> obtain ⟨i,I⟩ := step j J
  · exact ⟨i,fun x y X Y => (I x y X Y).2⟩
  · exact ⟨i,fun x y X Y => (I y x Y X).1⟩


open MasonGeneralRationalABC (Row)
open NamedContinuity (Center)
open CompletedOffCenterSecant0215 (value slope completeValue)
open DerivativeSeriesChart0155 (Chart)

theorem raw (p q : Row) (l k : Nat) {a b : Value} {X U V : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N)
    (HU : Center a b U) (HV : Center a b V) (SepUV : ∃ r, RelationalTail.Upper U r ∧ RelationalTail.Lower V r) :
    Agree (formed U (value p q l k a b X U) V (value p q l k a b X V)) (slope p q l k a b X U V) := by
  have US := NamedJointQuotient.supply O HU
  have VS := NamedJointQuotient.supply O HV
  have UA := NamedJointQuotient.agreement (a:=a) (b:=b) HU.1 HU.2.1
  have VA := NamedJointQuotient.agreement (a:=a) (b:=b) HV.1 HV.2.1
  have UC := (NamedGraph.trans HU.1 ⟨UA.2,UA.1⟩ UA).1
  have VC := (NamedGraph.trans HV.1 ⟨VA.2,VA.1⟩ VA).1
  obtain ⟨r,UR,VR⟩ := SepUV
  have U1 : Up U V := NamedPositiveWidth.cutoff UR VR
  have U2 : Up (NamedJointQuotient.pin a b U) (NamedJointQuotient.pin a b V) :=
    NamedPositiveWidth.cutoff (((FixedSorted.both HU.1 US UA r).2).mp UR)
      (((FixedSorted.both HV.1 VS VA r).1).mp VR)
  obtain ⟨FS,FC⟩ := completeValue p q l k O C HU
  obtain ⟨GS,GC⟩ := completeValue p q l k O C HV
  have E := endpoints HU.1 HV.1 HU.2.1 HV.2.1 US VS UC VC FS GS FC GC U1 U2 UA VA
  obtain ⟨S,_,B⟩ := CompletedPrimitiveMeans0235.bridge p q l k O C HU HV ⟨r,UR,VR⟩
  exact NamedGraph.trans S E B

theorem rawApproaches (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b X s P N) (HY : Center a b Y)
    {j : Int} (J : 0<j) :
    ∃ r : Int, 0<r ∧ ∀ U V, Center a b U → Center a b V → Close r Y U → Close r Y V →
      (∃ w, RelationalTail.Upper U w ∧ RelationalTail.Lower V w) →
      Close j (CompletedActualDerivative0200.name p q l k a b X Y)
        (formed U (value p q l k a b X U) V (value p q l k a b X V)) := by
  have J2 := mulPos (positive 1) J
  obtain ⟨r,R,T⟩ := CompletedOffCenterSecant0215.approaches p q l k O C HY J2
  refine ⟨r,R,fun U V HU HV CU CV SV => ?_⟩
  have E := raw p q l k O C HU HV SV
  exact NamedContinuity.join (CompletedOffCenterSecant0215.complete p q l k O C HU HV).1
    (T U V HU HV CU CV) (close_of_agree ⟨E.2,E.1⟩ J2)

#print axioms endpoints
#print axioms raw
#print axioms rawApproaches
end CoefficientPole.FormedEndpointStability0235
