import LogLocatedHeight0335
import LogInverseCut0340
set_option autoImplicit false
namespace CoefficientPole.LogInverseRounded0340
open ModulusZone (Value)
open RationalDensity (Graph)
open RelationalTail (Family Supply Cauchy Late Lower Upper lower_cutoff mid)
open MovingWindow (atom)
open RationalProgram (inv)
open EndpointMotion (add)
open OrientedCut (neg)
open CutAudit (lt)
open WindowSlope (le area)
open SymbolicResidual0015 (disp)
open SignedOrderCore (positive weak)
open AdjacentSplice (Same)
open LogPositivity0335 (interval)
open LogHeightBracket0335 (leftEndpoint)
open WindowOscillation (InWindow)
local notation "rightEndpoint" => (atom 8)

private theorem addStrict {a b : Value} (H : lt a b) (x : Value) :
    lt (add a x) (add b x) :=
  Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.strict_add H x

private theorem undo (h s : Value) : Same (add s (disp s h)) h := by
  simp only [Same,add,disp,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem cancel (h s : Value) : Same (add (add s h) (neg s)) h := by
  simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem subAdd (h s : Value) : Same (add (add h (neg s)) s) h := by
  rw [FamilyFTC.sym (add h (neg s)) s]
  exact undo h s

private theorem byZero (h : Value) : Same (add h (atom 0)) h := by simp [Same,add,AdjacentSplice.plus,atom]

private theorem dispPositive {a b : Value} (H : lt a b) : lt (atom 0) (disp a b) := by
  simpa only [lt,atom,Int.zero_mul,Int.mul_one] using RationalMeshMean0235.positiveGap H

private theorem negLtZero {d : Value} (P : lt (atom 0) d) : lt (neg d) (atom 0) := by
  have Z : 0<d.v := by simpa only [lt,atom,Int.zero_mul,Int.mul_one] using P
  simpa only [lt,atom,neg,Int.zero_mul,Int.mul_one] using Int.neg_lt_neg Z

private theorem areaLe {x y a b : Value} (XY : le x y) (P : le a b) :
    le (area x y a) (area x y b) := by
  let d := AdjacentSplice.delta y x
  have R := Int.mul_le_mul_of_nonneg_left P
    (Int.mul_nonneg (Int.sub_nonneg_of_le XY) (Int.le_of_lt (Int.mul_pos y.pos x.pos)))
  change d*a.v*((y.d*x.d)*b.d)≤d*b.v*((y.d*x.d)*a.d)
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using R

private theorem areaWidth {x y : Value} (X : lt (atom 1) x) (XY : lt x y) :
    le (area x y (inv x)) (disp x y) := by
  have XP := ReciprocalOrder0330.pointPositive (a:=atom 1) (by decide) (weak X)
  have M : le (inv x) (atom 1) := by
    rw [ReciprocalOrder0330.invPos XP]
    simpa [le,lt,atom] using weak X
  have E : Same (area x y (atom 1)) (disp x y) := by
    rw [TernarySecantControl0215.areaEq]
    simp [Same,RealLinear.mul,atom]
  exact GaugeReplay.carryLe rfl E (areaLe (weak XY) M)

private theorem sumLe {a b c d : Value} (A : le a b) (C : le c d) :
    le (add a c) (add b d) := by
  have L := Spike.Stack.monotone c A
  rw [FamilyFTC.sym c a,FamilyFTC.sym c b] at L
  exact FamilyFTC.trans L (Spike.Stack.monotone b C)

theorem stepAbove {x b r h : Value} (X : lt (atom 1) x) (B : lt x b) (RH : lt r h) :
    ∃ y, lt x y ∧ le y b ∧ lt (add r (area x y (inv x))) h := by
  let d := disp r h
  let s := add x d
  have XS : lt x s := GaugeReplay.carryLt
    (by rw [FamilyFTC.sym (atom 0) x]; exact byZero x)
    (by rw [FamilyFTC.sym d x]; rfl) (addStrict (dispPositive RH) x)
  obtain ⟨w,WB,WS,W⟩ := BoundedSeam.smaller b s
  have XW : lt x w := W.elim (fun E => E.symm ▸ B) (fun E => E.symm ▸ XS)
  let y := mid x w
  have M := TubePatch.middle XW
  have YB := FamilyFTC.trans (weak M.2) WB
  have YS := TubePatch.smaller M.2 WS
  have YD : lt (disp x y) d := GaugeReplay.carryLt rfl (cancel d x) (addStrict YS (neg x))
  have Z : lt (add r (disp x y)) h := by
    rw [FamilyFTC.sym r (disp x y)]
    exact GaugeReplay.carryLt rfl (by rw [FamilyFTC.sym d r]; exact undo h r) (addStrict YD r)
  exact ⟨y,M.1,YB,TubePatch.larger (Spike.Stack.monotone r (areaWidth X M.1)) Z⟩

private theorem backwardAlias (x y d : Value) :
    Same (add (add x (neg d)) (add d (neg y))) (disp y x) := by
  simp only [Same,add,disp,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

private theorem backwardShift (y d : Value) : Same (add y (add d (neg y))) d := by
  rw [FamilyFTC.sym d (neg y),FamilyFTC.sym y (add (neg y) d)]
  have E : Same (add (add (neg y) d) y) (add (add y d) (neg y)) := by
    simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  exact AdjacentSplice.same_trans E (cancel d y)

theorem stepBelow {a x r h : Value} (A : lt (atom 1) a) (X : lt a x) (RH : lt r h) :
    ∃ y, le a y ∧ lt y x ∧ lt (add r (area y x (inv y))) h := by
  let d := disp r h
  let s := add x (neg d)
  have SX : lt s x := GaugeReplay.carryLt (by rw [FamilyFTC.sym (neg d) x]; rfl)
    (by rw [FamilyFTC.sym (atom 0) x]; exact byZero x) (addStrict (negLtZero (dispPositive RH)) x)
  obtain ⟨t,AT,ST,TX⟩ : ∃ t, le a t ∧ le s t ∧ lt t x := by
    rcases Int.le_total (a.v*s.d) (s.v*a.d) with H|H
    · exact ⟨s,H,SignedOrderCore.refl _,SX⟩
    · exact ⟨a,SignedOrderCore.refl _,H,X⟩
  let y := mid t x
  have M := TubePatch.middle TX
  have AY := FamilyFTC.trans AT (weak M.1)
  have SY := TubePatch.larger ST M.1
  have YD : lt (disp y x) d := GaugeReplay.carryLt (backwardAlias x y d) (backwardShift y d)
    (addStrict SY (add d (neg y)))
  have Z : lt (add r (disp y x)) h := by
    rw [FamilyFTC.sym r (disp y x)]
    exact GaugeReplay.carryLt rfl (by rw [FamilyFTC.sym d r]; exact undo h r) (addStrict YD r)
  have Y := TubePatch.smaller A AY
  exact ⟨y,AY,M.2,TubePatch.larger (Spike.Stack.monotone r (areaWidth Y M.2)) Z⟩

theorem extendAbove {x b h : Value} (X : lt (atom 1) x) (B : lt x b)
    (P : Upper (interval (atom 1) x) h) :
    ∃ y, lt x y ∧ le y b ∧ Upper (interval (atom 1) y) h := by
  have A : 0<(atom 1).v := by decide
  have XP := ReciprocalOrder0330.pointPositive A (weak X)
  obtain ⟨S,C⟩ := ReciprocalIntegrable0335.ready A X
  obtain ⟨r,R,UR⟩ := CleanCut.roundedU S C P
  obtain ⟨y,XY,YB,YN⟩ := stepAbove X B R
  let W := area x y (inv x)
  let m := mid (add r W) h
  have M := TubePatch.middle YN
  let k := disp r m
  have WK : lt W k := GaugeReplay.carryLt (cancel W r) rfl (addStrict M.1 (neg r))
  have KH : lt (add r k) h := GaugeReplay.carryLt (undo m r).symm rfl M.2
  have Q := LogHeightBracket0335.upper XP WK
  exact ⟨y,XY,YB,(((LogPositivity0335.cocycle A X XY).2 h).2).mpr ⟨r,k,UR,Q,KH⟩⟩

theorem extendBelow {a x h : Value} (A : lt (atom 1) a) (X : lt a x)
    (P : Lower (interval (atom 1) x) h) :
    ∃ y, le a y ∧ lt y x ∧ Lower (interval (atom 1) y) h := by
  have P1 : 0<(atom 1).v := by decide
  have X1 := TubePatch.smaller A (weak X)
  obtain ⟨S,C⟩ := ReciprocalIntegrable0335.ready P1 X1
  obtain ⟨r,R,LR⟩ := CleanCut.roundedL S C P
  obtain ⟨y,AY,YX,B⟩ := stepBelow A X R
  have Y1 := TubePatch.smaller A AY
  obtain ⟨q,k,LQ,LK,Q⟩ := (((LogPositivity0335.cocycle P1 Y1 YX).2 r).1).mp LR
  have YP := ReciprocalOrder0330.pointPositive P1 (weak Y1)
  obtain ⟨IS,_⟩ := ReciprocalIntegrable0335.ready YP YX
  obtain ⟨j,J,i,I⟩ := LK
  obtain ⟨w,W⟩ := IS i
  have K := TubePatch.smaller (RelationalTail.pos J (I w W)) (LogPositivity0335.bounds YP W).2
  have HQ : lt h q := Int.lt_of_not_ge (fun H => Int.not_le_of_gt Q
    (FamilyFTC.trans (sumLe H (weak K)) (weak B)))
  obtain ⟨YS,YC⟩ := ReciprocalIntegrable0335.ready P1 Y1
  exact ⟨y,AY,YX,CutAudit.down (MetricChart.core YS YC) (weak HQ) LQ⟩

private theorem excludesAtRight {x : Value} (SX : Same x rightEndpoint) :
    Lower (interval (atom 1) x) (atom 1) := by
  have P : 0<(atom 1).v := by decide
  have P2 : 0<(atom 2).v := by decide
  have P4 : 0<(atom 4).v := by decide
  have O12 : lt (atom 1) (atom 2) := by decide
  have O24 : lt (atom 2) (atom 4) := by decide
  have O4X : lt (atom 4) x := GaugeReplay.carryLt rfl SX.symm (by decide)
  have O14 : lt (atom 1) (atom 4) := by decide
  let r : Value := ⟨3,8,positive 7⟩
  have L12 : Lower (interval (atom 1) (atom 2)) r := LogHeightBracket0335.lower P (by decide)
  have L24 : Lower (interval (atom 2) (atom 4)) r := LogHeightBracket0335.lower P2 (by decide)
  have L4X : Lower (interval (atom 4) x) r :=
    LogHeightBracket0335.lower P4
      (GaugeReplay.carryLt rfl (GaugeReplay.carryArea rfl SX.symm (WindowPacket.inv_same SX.symm)) (by decide))
  let t : Value := ⟨7,10,positive 9⟩
  have L14 : Lower (interval (atom 1) (atom 4)) t :=
    (((LogPositivity0335.cocycle P O12 O24).2 t).1).mpr ⟨r,r,L12,L24,by change lt t (add r r); decide⟩
  exact (((LogPositivity0335.cocycle P O14 O4X).2 (atom 1)).1).mpr
    ⟨t,r,L14,L4X,by change lt (atom 1) (add t r); decide⟩

private theorem excludesAtLeft {x : Value} (SX : Same x leftEndpoint) :
    Upper (interval (atom 1) x) (atom 1) :=
  LogHeightBracket0335.upper (by decide)
    (GaugeReplay.carryLt (GaugeReplay.carryArea rfl SX.symm rfl) rfl (by decide))

theorem interior : LogInverseCut0340.InteriorRound := by
  constructor
  · rintro x ⟨AX,XB⟩ U
    have X1 := TubePatch.smaller (show lt (atom 1) leftEndpoint from by decide) AX
    have B : lt x rightEndpoint := Int.lt_of_not_ge (fun E => by
      have SX : Same x rightEndpoint := Int.le_antisymm XB E
      obtain ⟨S,_⟩ := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) X1
      exact RelationalTail.disjoint S (excludesAtRight SX) U)
    obtain ⟨y,XY,YB,YH⟩ := extendAbove X1 B U
    exact ⟨y,XY,⟨FamilyFTC.trans AX (weak XY),YB⟩,YH⟩
  · rintro x ⟨AX,XB⟩ L
    have X1 := TubePatch.smaller (show lt (atom 1) leftEndpoint from by decide) AX
    have A : lt leftEndpoint x := Int.lt_of_not_ge (fun E => by
      have SX : Same x leftEndpoint := Int.le_antisymm E AX
      obtain ⟨S,_⟩ := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) X1
      exact RelationalTail.disjoint S L (excludesAtLeft SX))
    obtain ⟨y,AY,YX,YH⟩ := extendBelow (a:=leftEndpoint) (by decide) A L
    exact ⟨y,YX,⟨AY,FamilyFTC.trans (weak YX) XB⟩,YH⟩

theorem roundedL (x : Value) (L : LogInverseCut0340.L x) :
    ∃ y, lt x y ∧ LogInverseCut0340.L y := LogInverseCut0340.roundL interior x L
theorem roundedU (x : Value) (U : LogInverseCut0340.U x) :
    ∃ y, lt y x ∧ LogInverseCut0340.U y := LogInverseCut0340.roundU interior x U

#print axioms extendAbove
#print axioms extendBelow
#print axioms interior
end CoefficientPole.LogInverseRounded0340

