import LaurentMagnitude0145
import NetPowerRecode0135
import LaurentNetLeading0135
import LaurentRegularCenter0120
set_option autoImplicit false
namespace CoefficientPole.LaurentNetMagnitude0145
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late lower_cutoff)
open NamedContinuity (Center clip reverse)
open MetricChart (Close)
open MovingWindow (Near)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open IsolatedPoleGuard0035 (Apart)
open LaurentNetLeading0135 (Limit scaled coefficient)
open NonzeroLeadingPole0040 (PositiveTail NegativeTail)
open SquarefreeGuardTransfer (mag)

def AbsBound (B : Int) (F : Family) : Prop :=
  ∃ i, ∀ v, Late F i v → mag v.v≤B*v.d

/-- A unit tolerance spends only one unit of the absolute upper bound,
    irrespective of the representation denominator of the anchor. -/
theorem nearBound {u v : Value} {B : Int} (A : mag u.v≤B*u.d) (C : Near 1 u v) :
    mag v.v≤(B+1)*v.d := by
  have L := Int.lt_of_not_ge C.1
  have R := Int.lt_of_not_ge C.2
  change 1*(v.v*u.d-u.v*v.d)<u.d*v.d at L
  change 1*(u.v*v.d-v.v*u.d)<v.d*u.d at R
  rw [Int.one_mul] at L R
  rw [Int.mul_comm v.d u.d] at R
  have V := Int.le_natAbs (a:=u.v)
  have W := Int.le_natAbs (a:= -u.v)
  rw [Int.natAbs_neg] at W
  have P := Int.mul_le_mul_of_nonneg_right (Int.le_trans V A) (Int.le_of_lt v.pos)
  have Q := Int.mul_le_mul_of_nonneg_right (Int.le_trans W A) (Int.le_of_lt v.pos)
  rw [Int.neg_mul] at Q
  apply Int.le_of_mul_le_mul_right _ u.pos
  have E : (B+1)*v.d*u.d=(B*u.d)*v.d+u.d*v.d := by
    rw [Int.add_mul,Int.add_mul,Int.one_mul]
    congr 1 <;> ac_rfl
  rw [E]
  rcases Int.natAbs_eq v.v with Z|Z
  · change v.v=mag v.v at Z
    rw [←Z]
    omega
  · change v.v= -mag v.v at Z
    rw [Z,Int.neg_mul] at R
    omega

theorem carryAbs {F L : Family} (S : Supply L) {B : Int}
    (H : AbsBound B L) (C : Close 1 F L) : AbsBound (B+1) F := by
  obtain ⟨i,I⟩ := H
  obtain ⟨j,J⟩ := C
  obtain ⟨z,Z⟩ := S (max i j)
  refine ⟨j,fun v V => ?_⟩
  have E := J v z V (lower_cutoff (Nat.le_max_right ..) Z)
  exact nearBound (I z (lower_cutoff (Nat.le_max_left ..) Z)) ⟨E.2,E.1⟩

theorem localBound (p q : Row) (l k : Nat) {a b : Value} {X : Family}
    (O : CutAudit.lt a b) (H : Center a b X) (L : Limit p q l k a b X) :
    ∃ B r : Int, 0<B ∧ 0<r ∧ ∀ Y, Center a b Y → Close r X Y → Apart X Y →
      AbsBound B (scaled p q l k a b X Y) := by
  obtain ⟨r,R,T⟩ := L 1 (by decide)
  obtain ⟨y,_,CY,A,XY⟩ := LaurentRegularCenter0120.cofinal O H r R
  obtain ⟨S,C,_,Z⟩ := T _ CY XY A
  obtain ⟨B,i,I⟩ := EscapingNoCompletion2335.cauchyBound S C
  obtain ⟨u,U⟩ := S i
  have B0 : 0≤B := by
    apply Int.le_of_mul_le_mul_right _ u.pos
    rw [Int.zero_mul]
    exact Int.le_trans (Int.ofNat_zero_le u.v.natAbs) (I u U)
  have F := carryAbs S (show AbsBound B (scaled p q l k a b X (NamedGraph.constant y)) from ⟨i,I⟩) (reverse Z)
  have SL : Supply (coefficient p q l k a b X) := NamedQuotient.supply (SignedOrderCore.weak O) H _
  refine ⟨B+1+1,r,by omega,R,fun Y HY CY AP => ?_⟩
  exact carryAbs SL F (T Y HY CY AP).2.2.2

def TwoSided (d B : Int) (F : Family) : Prop :=
  ∃ i, ∀ v, Late F i v → v.d≤d*mag v.v ∧ mag v.v≤B*v.d

theorem combine {F : Family} {d B : Int} (D : 0<d) (H : AbsBound B F)
    (P : PositiveTail d F ∨ NegativeTail d F) : TwoSided d B F := by
  obtain ⟨i,I⟩ := H
  have A : ∃ j, ∀ v, Late F j v → RationalProgram.Away d v := by
    rcases P with ⟨j,J⟩|⟨j,J⟩
    · exact ⟨j,fun v V => .inl (J v V)⟩
    · exact ⟨j,fun v V => .inr (J v V)⟩
  obtain ⟨j,J⟩ := A
  exact ⟨max i j,fun v V =>
    ⟨(SquarefreeGuardTransfer.away_mag D).mp (J v (lower_cutoff (Nat.le_max_right ..) V)),
     I v (lower_cutoff (Nat.le_max_left ..) V)⟩⟩

/-- The net-scaled original quotient has uniform upper and strictly
    positive lower magnitudes on one punctured neighborhood. -/
theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (O : CutAudit.lt a b) {X : Family}
    (R : RootAt q a b X) (P : OrderAt p a b X l) (K : OrderAt q a b X k) :
    ∃ u v d B r, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      Center u v X ∧ 0<d ∧ 0<B ∧ 0<r ∧ Limit p q l k u v X ∧
      ∀ Y, Center u v Y → Close r X Y → Apart X Y → TwoSided d B (scaled p q l k u v X Y) := by
  obtain ⟨u,v,A,C,E,H,L,d,r,D,R',F⟩ := LaurentNetLeading0135.atRoot p q l k Q O R P K
  obtain ⟨B,s,BP,SP,T⟩ := localBound p q l k C H L
  have D2 := Int.mul_pos (SignedOrderCore.positive 1) D
  refine ⟨u,v,2*d,B,max r s,A,C,E,H,D2,BP,Int.lt_of_lt_of_le R' (Int.le_max_left ..),L,
    fun Y HY CY AP => ?_⟩
  have w := T Y HY (clip SP (Int.le_max_right ..) CY) AP
  have z := clip R' (Int.le_max_left ..) CY
  exact combine D2 w (F.elim (fun P => .inl (P.2 Y HY z AP)) (fun Q => .inr (Q.2 Y HY z AP)))


open AdjacentSplice (Same same_trans)
open MasonGuardRational (read)
open RationalProgram (inv)
open SymbolicResidual0015 (disp)
open RationalShiftFactor0000 (power)
open NamedBivariatePolynomial0030 (evaluate)
open WindowOscillation (InWindow)
local notation "M" => RealLinear.mul

abbrev rawRead (p q : Row) (y : Value) :=
  QuotientPacket.val (MasonGuardPacket.coefficients p) (MasonGuardPacket.coefficients q) y

def RawEstimate (d B : Int) (l k : Nat) (x y e : Value) : Prop :=
  if l≤k then
    let h := power (disp x y) (k-l)
    h.d*e.d ≤ d*mag e.v*mag h.v ∧ mag e.v*mag h.v ≤ B*h.d*e.d
  else
    let h := power (disp x y) (l-k)
    mag h.v*e.d ≤ d*mag e.v*h.d ∧ mag e.v*h.d ≤ B*mag h.v*e.d

private theorem boundedOfMag {B : Int} {v : Value} (H : mag v.v≤B*v.d) :
    FiniteIntervalBounds.Bounded B v := by
  have V := Int.le_natAbs (a:=v.v)
  have W := Int.le_natAbs (a:= -v.v)
  rw [Int.natAbs_neg] at W
  have E := Int.neg_le_neg (Int.le_trans W H)
  rw [Int.neg_neg] at E
  exact RationalProgram.box.mpr ⟨E,Int.le_trans V H⟩

private theorem nonzero {x : Value} {n : Int} (H : RationalProgram.Away n x) : x.v≠0 := by
  intro Z
  have P := x.pos
  rcases H with H|H <;> simp only [Z,Int.neg_zero,Int.mul_zero] at H <;> omega

theorem actualSample (p q : Row) (l k : Nat) (x y : Value) {d B : Int} (D : 0<d)
    (H : (disp x y).v≠0) (Q : (read q y).v≠0)
    (R : (CompletedJointCorrection0135.netNormalized p q l k x y).d ≤
      d*mag (CompletedJointCorrection0135.netNormalized p q l k x y).v)
    (S : mag (CompletedJointCorrection0135.netNormalized p q l k x y).v ≤
      B*(CompletedJointCorrection0135.netNormalized p q l k x y).d) :
    RawEstimate d B l k x y (rawRead p q y) := by
  let f := CompletedJointCorrection0135.netNormalized p q l k x y
  let u := M (FiniteHornerModulus.eval y (MasonGuardPacket.coefficients p)) (inv (read q y))
  let e := rawRead p q y
  have E : Same u e := CubicTiltFTC.prod rfl
    (WindowPacket.inv_same (MasonGuardPacket.readPacket q y).symm)
  have A := (SquarefreeGuardTransfer.away_mag D).mpr R
  have B' := boundedOfMag S
  have T := NetPowerRecode0135.net p q l k x y H Q
  unfold RawEstimate
  by_cases K : l≤k
  · rw [if_pos K] at T ⊢
    let h := power (disp x y) (k-l)
    have F : Same (M h e) f := same_trans (CubicTiltFTC.prod rfl E.symm) T.symm
    exact LaurentMagnitude0145.inverse D A B' F
  · rw [if_neg K] at T ⊢
    let h := power (disp x y) (l-k)
    change Same f (M (inv h) u) at T
    have C : Same (M h (M (inv h) u)) (M (M h u) (inv h)) := by
      simp [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    have W := CancelledHoleAudit2325.cancel_mul_inv h u (RationalJetRemainder0055.powerNonzero _ H _)
    have F : Same e (M h f) := same_trans E.symm
      (same_trans W.symm (same_trans C.symm (CubicTiltFTC.prod rfl T.symm)))
    exact LaurentMagnitude0145.direct D A B' F

/-- At one punctured completed endpoint, the estimate holds at every
    sufficiently late independent rational representative pair. A
    protected nonzero scaled result itself excludes a zero raw
    denominator, since reciprocal is totalized at zero. -/
theorem actualTail (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {d B : Int}
    (D : 0<d) (HX : Center a b X) (HY : Center a b Y) (A : Apart X Y)
    (Z : TwoSided d B (scaled p q l k a b X Y)) :
    ∃ i : Nat, ∀ j : Nat, i≤j → ∀ x y, InWindow x a b → InWindow y a b →
      Close (Int.ofNat j+1) X (NamedGraph.constant x) →
      Close (Int.ofNat j+1) Y (NamedGraph.constant y) →
      RawEstimate d B l k x y (rawRead p q y) := by
  obtain ⟨i,I⟩ := Z
  obtain ⟨n,t,NP,TP,T⟩ := CompletedDisplacementMargin0115.readings HX.1 HY.1 A
  obtain ⟨j,J⟩ := SignedOrderCore.oneRep TP
  change t=Int.ofNat j+1 at J
  refine ⟨max i j,fun s F x y WX WY CX CY => ?_⟩
  have R := I _ ⟨s,Nat.le_trans (Nat.le_max_left ..) F,x,y,WX,WY,CX,CY,rfl⟩
  have L : t≤Int.ofNat s+1 := J ▸ Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_max_right ..) F)) 1
  have H := nonzero (T x y (clip TP L CX) (clip TP L CY))
  have Q : (read q y).v≠0 := by
    intro E
    have Z : (CompletedJointCorrection0135.netNormalized p q l k x y).v=0 := by
      simp [CompletedJointCorrection0135.netNormalized,NamedBivariateGuard0030.quotient,
        CompletedJointCorrection0135.powered,RealLinear.mul,RationalProgram.inv,E,MovingWindow.atom]
    exact nonzero ((SquarefreeGuardTransfer.away_mag D).mpr R.1) Z
  exact actualSample p q l k x y D H Q R.1 R.2

theorem atRootRaw (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (O : CutAudit.lt a b) {X : Family}
    (R : RootAt q a b X) (P : OrderAt p a b X l) (K : OrderAt q a b X k) :
    ∃ u v d B r, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      Center u v X ∧ 0<d ∧ 0<B ∧ 0<r ∧ Limit p q l k u v X ∧
      ∀ Y, Center u v Y → Close r X Y → Apart X Y →
        ∃ i : Nat, ∀ j : Nat, i≤j → ∀ x y, InWindow x u v → InWindow y u v →
          Close (Int.ofNat j+1) X (NamedGraph.constant x) →
          Close (Int.ofNat j+1) Y (NamedGraph.constant y) →
          RawEstimate d B l k x y (rawRead p q y) := by
  obtain ⟨u,v,d,B,r,A,C,E,H,D,F,G,L,T⟩ := atRoot p q l k Q O R P K
  exact ⟨u,v,d,B,r,A,C,E,H,D,F,G,L,fun Y HY CY AP =>
    actualTail p q l k D H HY AP (T Y HY CY AP)⟩

#print axioms nearBound
#print axioms localBound
#print axioms atRoot
#print axioms actualSample
#print axioms actualTail
#print axioms atRootRaw
end CoefficientPole.LaurentNetMagnitude0145
