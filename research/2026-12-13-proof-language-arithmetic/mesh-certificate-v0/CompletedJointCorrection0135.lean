import JointResidualCorrection0135
import CompletedTwoMargin0125
set_option autoImplicit false
namespace CoefficientPole.CompletedJointCorrection0135
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedContinuity (Center clip)
open MetricChart (Close)
open NamedGraph (Agree constant)
open MovingWindow (Near atom)
open WindowOscillation (InWindow)
open SignedOrderCore (positive mulPos)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open NamedLeadingBivariate0010 (suffix suffixControl)
open NamedBivariateQuotientCongr0035 (TailAway)
open MasonGuardRational (E read)
open MasonGuardPacket (inverseStock)
open SymbolicResidual0015 (disp residual)
open RationalShiftFactor0000 (power)
open RationalProgram (Away inv)
open FiniteQuotientModulus (Control horner)
open IsolatedPoleGuard0035 (Apart)
open IntrinsicRootOrder2320 (OrderAt)
open SymbolicLeadingReceipt0000 (stockSlot)
open CompletedPuncturedOuter0030 (SampleAway)
open NamedResidualUniform0020 (Small)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open SquarefreeGuardTransfer (mag)
local notation "M" => RealLinear.mul

def powered (p : Row) (k : Nat) (x y : Value) : Value := M (power (disp x y) k) (read p y)
def netNormalized (p q : Row) (l k : Nat) : Value → Value → Value :=
  quotient (powered p k) (powered q l)

def correction (p q : Row) (l k : Nat) (x y : Value) : Value :=
  add (M (M (power (disp x y) l) (suffix p l x y)) (residual q k x y))
    (neg (M (M (power (disp x y) k) (suffix q k x y)) (residual p l x y)))

private theorem powControl {a b : Value} (k : Nat) :
    Control (fun x y => power (disp x y) k) a b :=
  CompletedTaylorCleared0055.powControl CompletedTaylorCleared0055.dispControl k

private theorem readControl (q : Row) {a b : Value} : Control (fun _ y => read q y) a b :=
  by
    have B := FiniteScalarModulus.major_bounds (inverseStock q)
    have C : Control (fun _ _ => inverseStock q) a b :=
      ⟨⟨_,B.1,fun _ _ _ _ => B.2⟩,fun j J => ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ =>
        CanonicalSecant.same_near J rfl⟩⟩
    exact C.product (horner (q.num.map atom)).flip

private theorem clipNat {X : Family} {x : Value} {s t : Nat} (A : s≤t)
    (B : Close (Int.ofNat t+1) X (constant x)) : Close (Int.ofNat s+1) X (constant x) :=
  clip (positive s) (Int.add_le_add_right (Int.ofNat_le.mpr A) _) B

private theorem smallMul {a b : Value} {X : Family} {F G : Value → Value → Value}
    (A : Small F a b X) (B : Control G a b) : Small (fun x y => M (G x y) (F x y)) a b X := by
  obtain ⟨n,N,D⟩ := B.bound
  intro j J
  obtain ⟨i,I⟩ := A (j*n) (mulPos J N)
  refine ⟨i,fun x y WX WY CX => ?_⟩
  have H := RateContinuity.pull J (RealLinear.slope (F x y) (atom 0) (G x y)) (D _ _ WX WY) (I _ _ WX WY CX)
  have T : Same (M (G x y) (F x y)) (M (F x y) (G x y)) := by
    simp [Same,RealLinear.mul,Int.mul_comm]
  have S : Same (atom 0) (M (atom 0) (G x y)) := by simp [Same,RealLinear.mul,atom]
  exact ⟨fun E => H.1 (GaugeReplay.carrySep T S E),fun E => H.2 (GaugeReplay.carrySep S T E)⟩

private theorem smallSub {a b : Value} {X : Family} {F G : Value → Value → Value}
    (A : Small F a b X) (B : Small G a b X) : Small (fun x y => add (F x y) (neg (G x y))) a b X := by
  intro j J
  have P := mulPos (positive 1) J
  obtain ⟨i,I⟩ := A (2*j) P
  obtain ⟨s,S⟩ := B (2*j) P
  refine ⟨max i s,fun x y WX WY CX => ?_⟩
  have H := I _ _ WX WY (clipNat (Nat.le_max_left ..) CX)
  have T := S _ _ WX WY (clipNat (Nat.le_max_right ..) CX)
  have U : Near j (add (F x y) (neg (G x y))) (add (atom 0) (neg (atom 0))) :=
    ⟨CircleCompletion.joinNear H.1 (fun E => T.2 (OrientedCut.reflected.mp E)),
      CircleCompletion.joinNear H.2 (fun E => T.1 (OrientedCut.reflected.mp E))⟩
  exact U

theorem correctionSmall (p q : Row) (l k : Nat) {a b : Value} {X : Family}
    (P : OrderAt p a b X l) (Q : OrderAt q a b X k) : Small (correction p q l k) a b X :=
  smallSub (smallMul (NamedResidualUniform0020.fixedYResidualNear q k (SymbolicShift0000.atNamedRoot q k Q).1)
    ((powControl l).product (suffixControl p l)))
    (smallMul (NamedResidualUniform0020.fixedYResidualNear p l (SymbolicShift0000.atNamedRoot p l P).1)
      ((powControl k).product (suffixControl q k)))

private theorem nz {v : Value} {n : Int} (A : Away n v) : v.v≠0 := by
  intro K
  have V := v.pos
  rcases A with A|A <;> simp only [K,Int.neg_zero,Int.mul_zero] at A <;> omega

private theorem correctionNear {d c z t : Value} {j k : Int} (J : 0<j) (K : 0<k)
    (D : Away k d) (C : Near (j*k) c (atom 0)) (H : Same (add (M d z) c) (M d t)) : Near j z t := by
  have A := (SquarefreeGuardTransfer.away_mag K).mp D
  have B := Int.lt_of_not_ge (fun W => (MarginScaleTransfer.zero_near.mp ⟨C.2,C.1⟩)
    ((SquarefreeGuardTransfer.away_mag (mulPos J K)).mpr W))
  have M0 : 0<mag d.v := Int.ofNat_lt.mpr (Int.natAbs_pos.mpr (nz D))
  apply ReciprocalCorrectionNear0020.near J H
  calc
    _ ≤ (j*mag c.v)*(k*mag d.v) := Int.mul_le_mul_of_nonneg_left A
      (Int.mul_nonneg (Int.le_of_lt J) (Int.ofNat_zero_le _))
    _ = (j*k*mag c.v)*mag d.v := by ac_rfl
    _ < c.d*mag d.v := Int.mul_lt_mul_of_pos_right B M0
    _ = _ := Int.mul_comm _ _

def Cross (p q : Row) (l k : Nat) : Prop :=
  ∀ x y, (powered q l x y).v≠0 → (suffix q k x y).v≠0 →
    let d := M (powered q l x y) (suffix q k x y)
    Same (add (M d (netNormalized p q l k x y)) (correction p q l k x y))
      (M d (quotient (suffix p l) (suffix q k) x y))


theorem completed (p q : Row) (l k : Nat) {a b : Value} {X Y : Family}
    (O : WindowSlope.le a b) (HX : Center a b X) (HY : Center a b Y)
    (P : OrderAt p a b X l) (Q : OrderAt q a b X k) (A : Apart X Y)
    (G : SampleAway q a b Y) {m : Int} (MP : 0<m)
    (S : TailAway (suffix q k) a b X Y m) :
    Supply (evaluate a b (netNormalized p q l k) X Y) ∧
    Supply (evaluate a b (quotient (suffix p l) (suffix q k)) X Y) ∧
    Agree (evaluate a b (netNormalized p q l k) X Y)
      (evaluate a b (quotient (suffix p l) (suffix q k)) X Y) := by
  obtain ⟨r,R,i,I⟩ := CompletedDisplacementMargin0115.latePower (a:=a) (b:=b) HX.1 HY.1 A l
  obtain ⟨s,SP,e,E⟩ := G
  obtain ⟨v,V⟩ := S
  let b0 := max i e
  have B0 : TailAway (powered q l) a b X Y (r*s) := by
    refine ⟨b0,?_⟩
    rintro _ ⟨t,T,x,y,WX,WY,CX,CY,rfl⟩
    have ii := Nat.le_trans (Nat.le_max_left i e) T
    have ee := Nat.le_trans (Nat.le_max_right i e) T
    exact SquarefreeGuardTransfer.away_product R SP
      (I _ ⟨t,ii,x,y,WX,WY,CX,CY,rfl⟩) (E y WY (clipNat ee CY))
  obtain ⟨c0,C0⟩ := B0
  obtain ⟨RS,RC⟩ := NamedBivariateGuard0030.completion O HX HY
    ((powControl k).product (readControl p)) ((powControl l).product (readControl q)) (mulPos R SP) ⟨c0,C0⟩
  obtain ⟨GS,GC⟩ := NamedBivariateGuard0030.completion O HX HY (suffixControl p l) (suffixControl q k) MP ⟨v,V⟩
  refine ⟨RS,GS,(RelationalTail.same_iff RS GS RC GC).mpr ((JoinAudit.close_iff RS GS RC GC).mp ?_)⟩
  let B := (r*s)*m
  have BP := mulPos (mulPos R SP) MP
  intro j n NP
  obtain ⟨h,H⟩ := correctionSmall p q l k P Q (n*B) (mulPos NP BP)
  let t := max j (max c0 (max v h))
  have ti : j≤t := Nat.le_max_left ..
  have tb : c0≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have tv : v≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have th : h≤t := Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  obtain ⟨x,WX,UX,CX⟩ := NamedContinuity.approximate O HX (positive t)
  obtain ⟨y,WY,UY,CY⟩ := NamedContinuity.approximate O HY (positive t)
  have LateAt (f : Value → Value → Value) (u : Nat) (U : u≤t) : Late (evaluate a b f X Y) u (f x y) :=
    ⟨t,U,x,y,⟨WX,UX⟩,⟨WY,UY⟩,CX,CY,rfl⟩
  have BG := C0 _ (LateAt (powered q l) c0 tb)
  have VG := V _ (LateAt (suffix q k) v tv)
  have HN := H x y ⟨WX,UX⟩ ⟨WY,UY⟩ (clipNat th CX)
  have Z := correctionNear NP BP (SquarefreeGuardTransfer.away_product (mulPos R SP) MP BG VG) HN
    (JointResidualCorrection0135.cross p q l k x y (nz BG) (nz VG))
  exact ⟨_,_,LateAt _ j ti,LateAt _ j ti,Z.1,Z.2⟩


theorem nearRoot (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (O : WindowSlope.le a b) (HX : Center a b X)
    (P : OrderAt p a b X l) (Q : OrderAt q a b X k) (N : 0<n)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ r : Int, 0<r ∧ ∀ Y, Center a b Y → Close r X Y → Apart X Y →
      Supply (evaluate a b (netNormalized p q l k) X Y) ∧
      Supply (evaluate a b (quotient (suffix p l) (suffix q k)) X Y) ∧
      Agree (evaluate a b (netNormalized p q l k) X Y)
        (evaluate a b (quotient (suffix p l) (suffix q k)) X Y) := by
  obtain ⟨r,R,U⟩ := CompletedTwoMargin0125.completed q k O HX Q N G
  obtain ⟨s,S,V⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O HX
  have N4 := mulPos (positive 1) (mulPos (positive 1) N)
  refine ⟨max r s,Int.lt_of_lt_of_le R (Int.le_max_left ..),fun Y HY XY AP => ?_⟩
  have RAW := CompletedSampleMargin0030.ofTailAway q (U Y HY (clip R (Int.le_max_left ..) XY) AP)
  obtain ⟨i,I⟩ := V Y HY (clip S (Int.le_max_right ..) XY)
  exact completed p q l k O HX HY P Q AP RAW N4
    ⟨i,fun z W => I z (CompletedSuffixQuotient0030.lift W)⟩

#print axioms correctionSmall
#print axioms completed
#print axioms nearRoot
end CoefficientPole.CompletedJointCorrection0135
