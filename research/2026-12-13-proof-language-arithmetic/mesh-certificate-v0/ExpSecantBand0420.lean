import ExpUniform0420
set_option autoImplicit false
namespace CoefficientPole.ExpSecantBand0420
open ModulusZone (Value)
open CutHost (Point rat less name)
open CutAudit (lt)
open WindowSlope (le)
open ClosureTag (Inside)
open RealGrid (guess)
open MovingWindow (atom)
open RelationalTail (Late lower_cutoff Lower Upper Supply Sep)
open NamedGraph (Agree)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (integrable graph)
open CompletedExpCut0400 (exp)
open ActualExpDerivative0415 (inverseSecant secant)
open RationalProgram (inv)

private theorem gapSep {x y : Value} (H : lt x y) : Sep (x.d*y.d) x y := by
  have E : 1≤y.v*x.d-x.v*y.d := Int.add_one_le_iff.mpr (Int.sub_pos_of_lt H)
  have F := Int.mul_le_mul_of_nonneg_left E (Int.le_of_lt (Int.mul_pos x.pos y.pos))
  simpa only [Int.mul_one] using F

private theorem invLt {x y : Value} (X : 0<x.v) (Y : 0<y.v) (H : lt x y) :
    lt (inv y) (inv x) := by
  exact Int.lt_of_not_ge (fun E => Int.not_le_of_gt H ((ReciprocalOrder0330.order_iff Y X).mp E))

private theorem positiveSupply {X F Y G : RelationalTail.Family}
    (SX : Supply X) (SF : Supply F) (SY : Supply Y) (SG : Supply G)
    (XY : AnchoredMean.Up X Y) : Supply (SignedQuotient.rate X F Y G) := by
  obtain ⟨n,N⟩ := SignedQuotient.positive XY F G
  intro i
  obtain ⟨z,Z⟩ := PrimitiveRate.supply SX SF SY SG XY (max n i)
  exact ⟨z,lower_cutoff (Nat.le_max_right ..) ((N _ (Nat.le_max_left ..) z).mpr Z)⟩

/-- For any strict rational bracket covering the two exp outputs,
    every sufficiently late signed secant value is inside that same
    bracket. The inputs and all four sample histories are independent. -/
theorem ascending {a b p q : Value} {U V : Point}
    (A : 0<a.v) (AB : lt a b) (O : Inside a b (rat (atom 1)))
    (X : Inside a b (exp U)) (Y : Inside a b (exp V))
    (UV : less U V) (P : 0<p.v) (L : (exp U).L p) (R : (exp V).U q) :
    Lower (secant U V) p ∧ Upper (secant U V) q := by
  have XY := CompletedExpOrder0400.strict UV
  obtain ⟨p',PP,L'⟩ := (exp U).core.left p L
  obtain ⟨p'',PP',L''⟩ := (exp U).core.left p' L'
  obtain ⟨q',QQ,R'⟩ := (exp V).core.right q R
  obtain ⟨q'',QQ',R''⟩ := (exp V).core.right q' R'
  have PQ : lt p'' q'' := by
    obtain ⟨z,Z,ZZ⟩ := XY
    exact TubePatch.smaller (CutAudit.separated (exp U).core L'' Z)
      (Int.le_of_lt (CutAudit.separated (exp V).core ZZ R''))
  have P' := ReciprocalOrder0330.pointPositive P (Int.le_of_lt PP)
  have P'' := ReciprocalOrder0330.pointPositive P' (Int.le_of_lt PP')
  have Q'' := ReciprocalOrder0330.pointPositive P'' (Int.le_of_lt PQ)
  have Q' := ReciprocalOrder0330.pointPositive Q'' (Int.le_of_lt QQ')
  have I := integrable A AB
  have W : RealWindow.Span a b (exp U) (exp V) := ⟨X.1,XY,Y.2⟩
  have M := WindowRate.restriction I.1 I.2 W
  have B : WindowRate.Patch graph a b p'' q'' (inv q'') (inv p'') := by
    intro x z AX _ PX QX F
    have XP := ReciprocalOrder0330.pointPositive A AX
    exact ⟨GaugeReplay.carryLe rfl F ((ReciprocalOrder0330.order_iff XP Q'').mpr (Int.le_of_lt QX)),
      GaugeReplay.carryLe F rfl ((ReciprocalOrder0330.order_iff P'' XP).mpr (Int.le_of_lt PX))⟩
  obtain ⟨RL,RU⟩ := WindowRate.bracket M B L'' R'' (invLt Q'' Q' QQ') (invLt P' P'' PP')
  let F := intrinsic graph O X
  let G := intrinsic graph O Y
  have RF := LogSeamCuts0345.ready I O X
  have RG := LogSeamCuts0345.ready I O Y
  have RX := RealGrid.ready (exp U)
  have RY := RealGrid.ready (exp V)
  have HF := WindowRate.wide XY
  have K := ActualLogDerivative0410.matchesRate A AB O X Y W
  have ST := PrimitiveRate.supply RX.1 RF.1 RY.1 RG.1 HF
  have SW := (WindowRate.ready M).1
  obtain ⟨h,H⟩ := SignedQuotient.positive HF F G
  obtain ⟨k,KP,n,N⟩ := HF
  have HA := WindowRate.wide UV
  have HU := RealGrid.ready U
  have HV := RealGrid.ready V
  have EU := NamedGraph.trans (CutHost.name_exact U).1
    (ExponentialProduct0405.rateOn A AB O X (CompletedDeductiveExp0400.every U))
    (CompletedExpContinuity0415.nameGuess U)
  have EV := NamedGraph.trans (CutHost.name_exact V).1
    (ExponentialProduct0405.rateOn A AB O Y (CompletedDeductiveExp0400.every V))
    (CompletedExpContinuity0415.nameGuess V)
  have HG := SignedSecantRecode0415.up HU.1 HV.1 HA ⟨EU.2,EU.1⟩ ⟨EV.2,EV.1⟩
  obtain ⟨s,SP,t,T⟩ := HG
  obtain ⟨i0,IP,il,IL⟩ := (FixedSorted.both ST SW K (inv q')).1.mpr RL
  obtain ⟨j0,JP,ju,JU⟩ := (FixedSorted.both ST SW K (inv p')).2.mpr RU
  let d := max (max n t) (max h (max il ju))
  have DN : n≤d := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have DT : t≤d := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have DH : h≤d := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have DI : il≤d := Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have DJ : ju≤d := Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have Bound : ∀ z, Late (inverseSecant O X Y) d z → le p' z ∧ le z q' := by
    intro z Z
    obtain ⟨v,LV,rfl⟩ := ReciprocalSecantSwap0410.backward
      (fun x y X Y => RelationalTail.pos KP (N x y (lower_cutoff DN X) (lower_cutoff DN Y)))
      (fun f g F G => RelationalTail.pos SP (T f g (lower_cutoff DT F) (lower_cutoff DT G))) Z
    have V0 := (H _ DH v).mp LV
    have A0 := RelationalTail.pos IP (IL v (lower_cutoff DI V0))
    have B0 := RelationalTail.pos JP (JU v (lower_cutoff DJ V0))
    have VP := ReciprocalOrder0330.pointPositive (ReciprocalOrder0330.invPositive Q') (Int.le_of_lt A0)
    have L0 := (ReciprocalOrder0330.order_iff VP (ReciprocalOrder0330.invPositive P')).mpr (Int.le_of_lt B0)
    have U0 := (ReciprocalOrder0330.order_iff (ReciprocalOrder0330.invPositive Q') VP).mpr (Int.le_of_lt A0)
    simpa only [ReciprocalOrder0330.involution P',ReciprocalOrder0330.involution Q'] using And.intro L0 U0
  have L0 : Lower (inverseSecant O X Y) p :=
    ⟨_,Int.mul_pos p.pos p'.pos,d,fun z Z =>
      CutMesh.right (Int.mul_pos p.pos p'.pos) (Bound z Z).1 (gapSep PP)⟩
  have U0 : Upper (inverseSecant O X Y) q :=
    ⟨_,Int.mul_pos q'.pos q.pos,d,fun z Z =>
      CutMesh.left (Int.mul_pos q'.pos q.pos) (Bound z Z).2 (gapSep QQ)⟩
  have E := SignedSecantRecode0415.positive HU RX HV RY RF RX RG RY
    HA ⟨EU.2,EU.1⟩ ⟨RX.2,RX.2⟩ ⟨EV.2,EV.1⟩ ⟨RY.2,RY.2⟩
  exact ⟨(FixedSorted.both (positiveSupply HU.1 RX.1 HV.1 RY.1 HA)
    (positiveSupply RF.1 RX.1 RG.1 RY.1 ⟨s,SP,t,T⟩) E p).1.mpr L0,
    (FixedSorted.both (positiveSupply HU.1 RX.1 HV.1 RY.1 HA)
    (positiveSupply RF.1 RX.1 RG.1 RY.1 ⟨s,SP,t,T⟩) E q).2.mpr U0⟩

#print axioms ascending
end CoefficientPole.ExpSecantBand0420
