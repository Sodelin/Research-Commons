import TruePoleSigned0040
import PoleParity0010
import CompletedPoleMagnitude0040
set_option autoImplicit false
namespace CoefficientPole.CompletedPoleParity0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late lower_cutoff Lower Upper)
open NamedContinuity (Center approximate clip)
open NamedGraph (constant)
open MetricChart (Close)
open NamedBivariatePolynomial0030 (evaluate)
open NonzeroLeadingPole0040 (PositiveTail NegativeTail)
open RationalShiftFactor0000 (power)
open NamedSynchronized0020 (normalized)
open SymbolicResidual0015 (disp)
open ReducedCompletionAgreement2330 (raw)
open AdjacentSplice (Same)

def Positive (F : Family) : Prop := ∃ i, ∀ z, Late F i z → 0<z.v
def Negative (F : Family) : Prop := ∃ i, ∀ z, Late F i z → z.v<0

private theorem signDisp (x y : Value) : (0<(disp x y).v ↔ CutAudit.lt x y) ∧
    ((disp x y).v<0 ↔ CutAudit.lt y x) := by
  simp only [disp,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg,CutAudit.lt,Int.neg_mul]
  rw [←Int.sub_eq_add_neg]
  exact ⟨⟨Int.lt_of_sub_pos,Int.sub_pos_of_lt⟩,⟨Int.lt_of_sub_neg,Int.sub_neg_of_lt⟩⟩

/-- A cut between X and Y gives a strict orientation for all sufficiently
    fine independent rational approximants; no rational center is chosen. -/
theorem orientations {X Y : Family} {a b : Value} (CX : Center a b X) (CY : Center a b Y) {r : Value} :
    (Upper X r ∧ Lower Y r → ∃ n : Nat, ∀ x y, Close (Int.ofNat n+1) X (constant x) →
      Close (Int.ofNat n+1) Y (constant y) → 0<(disp x y).v) ∧
    (Lower X r ∧ Upper Y r → ∃ n : Nat, ∀ x y, Close (Int.ofNat n+1) X (constant x) →
      Close (Int.ofNat n+1) Y (constant y) → (disp x y).v<0) := by
  obtain ⟨⟨l,L⟩,⟨u,U⟩⟩ := CutShape.inhabited CX.1 CX.2.1
  obtain ⟨⟨v,V⟩,⟨w,W⟩⟩ := CutShape.inhabited CY.1 CY.2.1
  constructor
  · rintro ⟨A,B⟩
    obtain ⟨s,S,P⟩ := MetricChart.inside CX.1 L A
    obtain ⟨t,T,Q⟩ := MetricChart.inside CY.1 B W
    obtain ⟨n,N⟩ := SignedOrderCore.oneRep (Int.lt_of_lt_of_le S (Int.le_max_left s t))
    change max s t=Int.ofNat n+1 at N
    refine ⟨n,fun x y H J => (signDisp x y).1.mpr ?_⟩
    have Xr := (P x (clip S (N ▸ Int.le_max_left s t) H)).2
    have RY := (Q y (clip T (N ▸ Int.le_max_right s t) J)).1
    exact Int.lt_of_not_ge (fun F => Int.not_le_of_gt Xr (Spike.Stack.transV (SignedOrderCore.weak RY) F))
  · rintro ⟨A,B⟩
    obtain ⟨s,S,P⟩ := MetricChart.inside CX.1 A U
    obtain ⟨t,T,Q⟩ := MetricChart.inside CY.1 V B
    obtain ⟨n,N⟩ := SignedOrderCore.oneRep (Int.lt_of_lt_of_le S (Int.le_max_left s t))
    change max s t=Int.ofNat n+1 at N
    refine ⟨n,fun x y H J => (signDisp x y).2.mpr ?_⟩
    have RX := (P x (clip S (N ▸ Int.le_max_left s t) H)).1
    have YR := (Q y (clip T (N ▸ Int.le_max_right s t) J)).2
    exact Int.lt_of_not_ge (fun F => Int.not_le_of_gt YR (Spike.Stack.transV (SignedOrderCore.weak RX) F))

private theorem rawPair (p q : Row) (k : Nat) (x y : Value) :
    Same (normalized p q k x y)
      (RealLinear.mul (power (disp x y) k)
        (QuotientPacket.val (MasonGuardPacket.coefficients p) (MasonGuardPacket.coefficients q) y)) :=
  CubicTiltFTC.prod rfl (CubicTiltFTC.prod rfl (WindowPacket.inv_same (MasonGuardPacket.readPacket q y).symm))

private theorem samePos {z w : Value} (E : Same z w) (A : 0<z.v) : 0<w.v := by
  have P := Int.mul_pos A w.pos
  change z.v*w.d=w.v*z.d at E
  rw [E] at P
  exact Int.lt_of_mul_lt_mul_right (by simpa only [Int.zero_mul] using P : 0*z.d < w.v*z.d) (Int.le_of_lt z.pos)

private theorem sameNeg {z w : Value} (E : Same z w) (A : z.v<0) : w.v<0 :=
  by
    have P := Int.mul_neg_of_neg_of_pos A w.pos
    change z.v*w.d=w.v*z.d at E
    rw [E] at P
    exact Int.lt_of_mul_lt_mul_right (by simpa only [Int.zero_mul] using P : w.v*z.d < 0*z.d) (Int.le_of_lt z.pos)

/-- Undo normalized sign using the eventual sign of the displacement power. -/
theorem transport (p q : Row) (k : Nat) {a b : Value} (O : WindowSlope.le a b)
    {X Y : Family} (CX : Center a b X)
    (s : Nat)
    (S : ∀ x y, Close (Int.ofNat s+1) X (constant x) → Close (Int.ofNat s+1) Y (constant y) →
      0<(power (disp x y) k).v) {d : Int} (D : 0<d) :
    (PositiveTail d (evaluate a b (normalized p q k) X Y) → Positive (raw p q a b Y)) ∧
    (NegativeTail d (evaluate a b (normalized p q k) X Y) → Negative (raw p q a b Y)) := by
  have W {j : Nat} (J : s≤j) {y : Value} (Y0 : Close (Int.ofNat j+1) Y (constant y)) :
      ∃ x, WindowOscillation.InWindow x a b ∧ Close (Int.ofNat j+1) X (constant x) ∧
        0<(power (disp x y) k).v := by
    obtain ⟨x,L,U,C⟩ := approximate O CX (SignedOrderCore.positive j)
    have E : Int.ofNat s+1≤Int.ofNat j+1 := Int.add_le_add_right (Int.ofNat_le.mpr J) _
    exact ⟨x,⟨L,U⟩,C,S x y (clip (SignedOrderCore.positive s) E C) (clip (SignedOrderCore.positive s) E Y0)⟩
  constructor
  · rintro ⟨i,I⟩
    refine ⟨max s i,?_⟩
    rintro _ ⟨j,J,y,Y,C,rfl⟩
    obtain ⟨x,X,XC,P⟩ := W (Nat.le_trans (Nat.le_max_left ..) J) C
    have A := I _ ⟨j,Nat.le_trans (Nat.le_max_right ..) J,x,y,X,Y,XC,C,rfl⟩
    have H := samePos (rawPair p q k x y) (SignedOrderCore.reflectPos D (Int.lt_of_lt_of_le (normalized p q k x y).pos A))
    exact SignedOrderCore.reflectPos P H
  · rintro ⟨i,I⟩
    refine ⟨max s i,?_⟩
    rintro _ ⟨j,J,y,Y,C,rfl⟩
    obtain ⟨x,X,XC,P⟩ := W (Nat.le_trans (Nat.le_max_left ..) J) C
    have A := I _ ⟨j,Nat.le_trans (Nat.le_max_right ..) J,x,y,X,Y,XC,C,rfl⟩
    have H := sameNeg (rawPair p q k x y)
      (by have E := SignedOrderCore.reflectPos D (Int.lt_of_lt_of_le (normalized p q k x y).pos A)
          simpa using Int.neg_lt_neg E)
    exact SignedOrderCore.ltUnscale P (by simpa only [Int.mul_zero] using H)

theorem flipTransport (p q : Row) (k : Nat) {a b : Value} (O : WindowSlope.le a b)
    {X Y : Family} (CX : Center a b X)
    (s : Nat)
    (S : ∀ x y, Close (Int.ofNat s+1) X (constant x) → Close (Int.ofNat s+1) Y (constant y) →
      (power (disp x y) k).v<0) {d : Int} (D : 0<d) :
    (PositiveTail d (evaluate a b (normalized p q k) X Y) → Negative (raw p q a b Y)) ∧
    (NegativeTail d (evaluate a b (normalized p q k) X Y) → Positive (raw p q a b Y)) := by
  have W {j : Nat} (J : s≤j) {y : Value} (Y0 : Close (Int.ofNat j+1) Y (constant y)) :
      ∃ x, WindowOscillation.InWindow x a b ∧ Close (Int.ofNat j+1) X (constant x) ∧
        (power (disp x y) k).v<0 := by
    obtain ⟨x,L,U,C⟩ := approximate O CX (SignedOrderCore.positive j)
    have E : Int.ofNat s+1≤Int.ofNat j+1 := Int.add_le_add_right (Int.ofNat_le.mpr J) _
    exact ⟨x,⟨L,U⟩,C,S x y (clip (SignedOrderCore.positive s) E C) (clip (SignedOrderCore.positive s) E Y0)⟩
  constructor
  · rintro ⟨i,I⟩
    refine ⟨max s i,?_⟩
    rintro _ ⟨j,J,y,Y,C,rfl⟩
    obtain ⟨x,X,XC,P⟩ := W (Nat.le_trans (Nat.le_max_left ..) J) C
    have A := I _ ⟨j,Nat.le_trans (Nat.le_max_right ..) J,x,y,X,Y,XC,C,rfl⟩
    have H := samePos (rawPair p q k x y) (SignedOrderCore.reflectPos D (Int.lt_of_lt_of_le (normalized p q k x y).pos A))
    exact Int.lt_of_sub_pos (show 0<0-(QuotientPacket.val (MasonGuardPacket.coefficients p) (MasonGuardPacket.coefficients q) y).v by
      rw [Int.zero_sub]
      exact SignedOrderCore.reflectPos (Int.neg_pos_of_neg P) (by simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using H))
  · rintro ⟨i,I⟩
    refine ⟨max s i,?_⟩
    rintro _ ⟨j,J,y,Y,C,rfl⟩
    obtain ⟨x,X,XC,P⟩ := W (Nat.le_trans (Nat.le_max_left ..) J) C
    have A := I _ ⟨j,Nat.le_trans (Nat.le_max_right ..) J,x,y,X,Y,XC,C,rfl⟩
    have H := sameNeg (rawPair p q k x y)
      (by have E := SignedOrderCore.reflectPos D (Int.lt_of_lt_of_le (normalized p q k x y).pos A)
          simpa using Int.neg_lt_neg E)
    exact SignedOrderCore.reflectPos (Int.neg_pos_of_neg P) (by simpa only [Int.neg_mul] using Int.neg_pos_of_neg H)

theorem sides (p q : Row) (k : Nat) {a b : Value} (O : WindowSlope.le a b)
    {X Y : Family} (CX : Center a b X) (CY : Center a b Y)
    {d : Int} (D : 0<d) :
    let F := evaluate a b (normalized p q k) X Y
    let Q := raw p q a b Y
    ((∃ r, Upper X r ∧ Lower Y r) →
      (PositiveTail d F → Positive Q) ∧ (NegativeTail d F → Negative Q)) ∧
    ((∃ r, Lower X r ∧ Upper Y r) →
      (∀ j, k=j+j → (PositiveTail d F → Positive Q) ∧ (NegativeTail d F → Negative Q)) ∧
      (∀ j, k=j+j+1 → (PositiveTail d F → Negative Q) ∧ (NegativeTail d F → Positive Q))) := by
  constructor
  · rintro ⟨r,H⟩
    obtain ⟨i,I⟩ := (orientations CX CY (r:=r)).1 H
    apply transport p q k O CX i _ D
    intro x y X Y
    rw [PoleParity0010.numeratorPower]
    have A := I x y X Y
    induction k with
    | zero => change (0:Int)<1; decide
    | succ k E => rw [Int.pow_succ]; exact Int.mul_pos E A
  · rintro ⟨r,H⟩
    obtain ⟨i,I⟩ := (orientations CX CY (r:=r)).2 H
    refine ⟨fun j E => ?_,fun j E => ?_⟩
    · apply transport p q k O CX i _ D
      intro x y X Y
      rw [E]
      exact PoleParity0010.positiveEven (Int.ne_of_lt (I x y X Y)) j
    · apply flipTransport p q k O CX i _ D
      intro x y X Y
      rw [E]
      exact PoleParity0010.negativeOdd (I x y X Y) j

#print axioms sides
#print axioms orientations
#print axioms transport
#print axioms flipTransport
end CoefficientPole.CompletedPoleParity0045
