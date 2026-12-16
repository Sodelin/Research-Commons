import CompletedPoleParity0045
set_option autoImplicit false
namespace CoefficientPole.LaurentNetParity0135
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late)
open NamedContinuity (Center clip)
open NamedGraph (constant)
open MetricChart (Close)
open NamedBivariatePolynomial0030 (evaluate)
open CompletedPoleParity0045 (Positive Negative orientations)
open NamedSynchronized0020 (normalized)
open SymbolicResidual0015 (disp)
open RationalShiftFactor0000 (power)
open RationalProgram (inv)
open ReducedCompletionAgreement2330 (raw)
open AdjacentSplice (Same)
open SignedOrderCore (positive)
local notation "M" => RealLinear.mul
def count (l k : Nat) := (k-l)+(l-k)

def multiplier (l k : Nat) (h : Value) :=
  if l≤k then power h (count l k) else inv (power h (count l k))

private theorem inversePos {s : Value} (h : 0<s.v) : 0<(inv s).v := by
  rw [inv,dif_pos h]
  exact s.pos

private theorem inverseNeg {s : Value} (h : s.v<0) : (inv s).v<0 := by
  rw [inv,dif_neg ((fun A => Int.not_le_of_gt h (Int.le_of_lt A))),dif_pos (Int.neg_pos_of_neg h)]
  simpa only [Int.neg_zero] using Int.neg_lt_neg s.pos

private theorem powPos {h : Value} (A : 0<h.v) (k : Nat) : 0<(power h k).v := by
  induction k with
  | zero => change (0 : Int)<1; decide
  | succ j J => exact Int.mul_pos A J

theorem right {l k : Nat} {h : Value} (H : 0<h.v) : 0<(multiplier l k h).v := by
  unfold multiplier
  split
  · exact powPos H _
  · exact inversePos (powPos H _)

theorem leftEven {l k j : Nat} {h : Value} (H : h.v<0) (J : count l k=j+j) :
    0<(multiplier l k h).v := by
  unfold multiplier
  rw [J]
  split
  · exact PoleParity0010.positiveEven (Int.ne_of_lt H) j
  · exact inversePos (PoleParity0010.positiveEven (Int.ne_of_lt H) j)

theorem leftOdd {l k j : Nat} {h : Value} (H : h.v<0) (J : count l k=j+j+1) :
    (multiplier l k h).v<0 := by
  unfold multiplier
  rw [J]
  split
  · exact PoleParity0010.negativeOdd H j
  · exact inverseNeg (PoleParity0010.negativeOdd H j)

private theorem samePos {z w : Value} (E : Same z w) (A : 0<z.v) : 0<w.v := by
  have P := Int.mul_pos A w.pos
  change z.v*w.d=w.v*z.d at E
  rw [E] at P
  exact Int.lt_of_mul_lt_mul_right (by simpa only [Int.zero_mul] using P : 0*z.d < w.v*z.d) (Int.le_of_lt z.pos)

private theorem sameNeg {z w : Value} (E : Same z w) (A : z.v<0) : w.v<0 := by
  have P := Int.mul_neg_of_neg_of_pos A w.pos
  change z.v*w.d=w.v*z.d at E
  rw [E] at P
  exact Int.lt_of_mul_lt_mul_right (by simpa only [Int.zero_mul] using P : w.v*z.d < 0*z.d) (Int.le_of_lt z.pos)

def paired (p q : Row) (l k : Nat) (x y : Value) : Value :=
  M (multiplier l k (disp x y))
    (QuotientPacket.val (MasonGuardPacket.coefficients p) (MasonGuardPacket.coefficients q) y)

theorem recover (p q : Row) (l k : Nat) {f : Value → Value → Value} {a b : Value}
    (O : WindowSlope.le a b) {X Y : Family} (CX : Center a b X)
    (s : Nat)
    (E : ∀ x y, WindowOscillation.InWindow x a b → WindowOscillation.InWindow y a b →
      Close (Int.ofNat s+1) X (constant x) → Close (Int.ofNat s+1) Y (constant y) →
      Same (f x y) (paired p q l k x y))
    (G : ∀ x y, Close (Int.ofNat s+1) X (constant x) →
      Close (Int.ofNat s+1) Y (constant y) → 0<(multiplier l k (disp x y)).v) :
    (Positive (evaluate a b f X Y) → Positive (raw p q a b Y)) ∧
    (Negative (evaluate a b f X Y) → Negative (raw p q a b Y)) := by
  constructor <;> rintro ⟨i,I⟩
  · refine ⟨max s i,?_⟩
    rintro _ ⟨j,J,y,W,C,rfl⟩
    obtain ⟨x,L,U,X⟩ := NamedContinuity.approximate O CX (positive j)
    have D : Int.ofNat s+1≤Int.ofNat j+1 :=
      Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_max_left ..) J)) _
    have P := G x y (clip (positive s) D X) (clip (positive s) D C)
    have A := I _ ⟨j,Nat.le_trans (Nat.le_max_right ..) J,x,y,⟨L,U⟩,W,X,C,rfl⟩
    exact SignedOrderCore.reflectPos P (samePos (E x y ⟨L,U⟩ W (clip (positive s) D X) (clip (positive s) D C)) A)
  · refine ⟨max s i,?_⟩
    rintro _ ⟨j,J,y,W,C,rfl⟩
    obtain ⟨x,L,U,X⟩ := NamedContinuity.approximate O CX (positive j)
    have D : Int.ofNat s+1≤Int.ofNat j+1 :=
      Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_max_left ..) J)) _
    have P := G x y (clip (positive s) D X) (clip (positive s) D C)
    have A := I _ ⟨j,Nat.le_trans (Nat.le_max_right ..) J,x,y,⟨L,U⟩,W,X,C,rfl⟩
    exact SignedOrderCore.ltUnscale P (by simpa only [Int.mul_zero] using sameNeg (E x y ⟨L,U⟩ W (clip (positive s) D X) (clip (positive s) D C)) A)

theorem recoverFlip (p q : Row) (l k : Nat) {f : Value → Value → Value} {a b : Value}
    (O : WindowSlope.le a b) {X Y : Family} (CX : Center a b X)
    (s : Nat)
    (E : ∀ x y, WindowOscillation.InWindow x a b → WindowOscillation.InWindow y a b →
      Close (Int.ofNat s+1) X (constant x) → Close (Int.ofNat s+1) Y (constant y) →
      Same (f x y) (paired p q l k x y))
    (G : ∀ x y, Close (Int.ofNat s+1) X (constant x) →
      Close (Int.ofNat s+1) Y (constant y) → (multiplier l k (disp x y)).v<0) :
    (Positive (evaluate a b f X Y) → Negative (raw p q a b Y)) ∧
    (Negative (evaluate a b f X Y) → Positive (raw p q a b Y)) := by
  constructor <;> rintro ⟨i,I⟩
  · refine ⟨max s i,?_⟩
    rintro _ ⟨j,J,y,W,C,rfl⟩
    obtain ⟨x,L,U,X⟩ := NamedContinuity.approximate O CX (positive j)
    have D : Int.ofNat s+1≤Int.ofNat j+1 :=
      Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_max_left ..) J)) _
    have P := G x y (clip (positive s) D X) (clip (positive s) D C)
    have A := I _ ⟨j,Nat.le_trans (Nat.le_max_right ..) J,x,y,⟨L,U⟩,W,X,C,rfl⟩
    have H := samePos (E x y ⟨L,U⟩ W (clip (positive s) D X) (clip (positive s) D C)) A
    exact Int.lt_of_sub_pos (show 0<0-(QuotientPacket.val (MasonGuardPacket.coefficients p) (MasonGuardPacket.coefficients q) y).v by
      rw [Int.zero_sub]
      exact SignedOrderCore.reflectPos (Int.neg_pos_of_neg P) (by simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using H))
  · refine ⟨max s i,?_⟩
    rintro _ ⟨j,J,y,W,C,rfl⟩
    obtain ⟨x,L,U,X⟩ := NamedContinuity.approximate O CX (positive j)
    have D : Int.ofNat s+1≤Int.ofNat j+1 :=
      Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_trans (Nat.le_max_left ..) J)) _
    have P := G x y (clip (positive s) D X) (clip (positive s) D C)
    have A := I _ ⟨j,Nat.le_trans (Nat.le_max_right ..) J,x,y,⟨L,U⟩,W,X,C,rfl⟩
    have H := sameNeg (E x y ⟨L,U⟩ W (clip (positive s) D X) (clip (positive s) D C)) A
    exact SignedOrderCore.reflectPos (Int.neg_pos_of_neg P) (by simpa only [Int.neg_mul] using Int.neg_pos_of_neg H)

def Event (p q : Row) (l k : Nat) (f : Value → Value → Value) (a b : Value) (X Y : Family) :=
  ∃ s : Nat, ∀ x y, WindowOscillation.InWindow x a b → WindowOscillation.InWindow y a b →
    Close (Int.ofNat s+1) X (constant x) → Close (Int.ofNat s+1) Y (constant y) →
    Same (f x y) (paired p q l k x y)

theorem sides (p q : Row) (l k : Nat) {f : Value → Value → Value} {a b : Value}
    (O : WindowSlope.le a b) {X Y : Family} (CX : Center a b X) (CY : Center a b Y)
    (A : Event p q l k f a b X Y) :
    let F := evaluate a b f X Y
    let R := raw p q a b Y
    ((∃ r, RelationalTail.Upper X r ∧ RelationalTail.Lower Y r) →
      (Positive F → Positive R) ∧ (Negative F → Negative R)) ∧
    ((∃ r, RelationalTail.Lower X r ∧ RelationalTail.Upper Y r) →
      (∀ j, count l k=j+j → (Positive F → Positive R) ∧ (Negative F → Negative R)) ∧
      (∀ j, count l k=j+j+1 → (Positive F → Negative R) ∧ (Negative F → Positive R))) := by
  obtain ⟨s,E⟩ := A
  have recode (i : Nat) (I : s≤i) (x y : Value)
      (WX : WindowOscillation.InWindow x a b) (WY : WindowOscillation.InWindow y a b)
      (HX : Close (Int.ofNat i+1) X (constant x)) (HY : Close (Int.ofNat i+1) Y (constant y)) :
      Same (f x y) (paired p q l k x y) :=
    E x y WX WY (clip (positive s) (Int.add_le_add_right (Int.ofNat_le.mpr I) _) HX)
      (clip (positive s) (Int.add_le_add_right (Int.ofNat_le.mpr I) _) HY)
  constructor
  · rintro ⟨r,H⟩
    obtain ⟨i,I⟩ := (orientations CX CY (r:=r)).1 H
    apply recover p q l k O CX (max s i) (recode _ (Nat.le_max_left ..))
    intro x y HX HY
    have J := Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_max_right s i)) 1
    exact right (I x y (clip (positive i) J HX) (clip (positive i) J HY))
  · rintro ⟨r,H⟩
    obtain ⟨i,I⟩ := (orientations CX CY (r:=r)).2 H
    have D (x y : Value) (HX : Close (Int.ofNat (max s i)+1) X (constant x))
        (HY : Close (Int.ofNat (max s i)+1) Y (constant y)) : (disp x y).v<0 := by
      have J := Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_max_right s i)) 1
      exact I x y (clip (positive i) J HX) (clip (positive i) J HY)
    exact ⟨fun j J => recover p q l k O CX (max s i) (recode _ (Nat.le_max_left ..))
      (fun x y X Y => leftEven (D x y X Y) J),
      fun j J => recoverFlip p q l k O CX (max s i) (recode _ (Nat.le_max_left ..))
      (fun x y X Y => leftOdd (D x y X Y) J)⟩

#print axioms sides
#print axioms recoverFlip
#print axioms leftOdd
#print axioms recover
end CoefficientPole.LaurentNetParity0135
