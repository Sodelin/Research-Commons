import LaurentNumeratorOrder0130
import TaylorRemainderLimit0100
set_option autoImplicit false
namespace CoefficientPole.CompletedNumeratorOrder0130
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedContinuity (Center clip)
open MetricChart (Close)
open NamedGraph (Agree constant)
open MovingWindow (atom Near)
open WindowOscillation (InWindow)
open SignedOrderCore (positive mulPos)
open FiniteQuotientModulus (Control)
open ControlledQuotientJets0050 (ListControl leading tail)
open HigherQuotientRemainder0050 (head slots step residual)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
local notation "M" => RealLinear.mul
abbrev F := Value → Value → Value
abbrev L := Value → Value → List Value
variable {a b : Value} {X : Family}

def AN (a b : Value) (X : Family) (f g : F) :=
  ∀ j : Int, 0<j → ∃ i : Nat, ∀ x y, InWindow x a b → InWindow y a b →
    Close (Int.ofNat i+1) X (constant x) → Near j (f x y) (g x y)

private theorem cut {i t : Nat} {x : Value} (H : i≤t) (C : Close (Int.ofNat t+1) X (constant x)) :
    Close (Int.ofNat i+1) X (constant x) :=
  clip (positive i) (Int.add_le_add_right (Int.ofNat_le.mpr H) _) C

private theorem refl (f : F) : AN a b X f f :=
  fun _ J => ⟨0,fun _ _ _ _ _ => CanonicalSecant.same_near J rfl⟩

private theorem addAN {f g u v : F} (A : AN a b X f g) (B : AN a b X u v) :
    AN a b X (fun x y => add (f x y) (u x y)) (fun x y => add (g x y) (v x y)) := by
  intro j J
  have P := mulPos (positive 1) J
  obtain ⟨i,I⟩ := A (2*j) P
  obtain ⟨s,S⟩ := B (2*j) P
  refine ⟨max i s,fun x y WX WY C => ?_⟩
  have H := I x y WX WY (cut (Nat.le_max_left ..) C)
  have K := S x y WX WY (cut (Nat.le_max_right ..) C)
  exact ⟨CircleCompletion.joinNear H.1 K.1,CircleCompletion.joinNear H.2 K.2⟩

private theorem negAN {f g : F} (H : AN a b X f g) :
    AN a b X (fun x y => neg (f x y)) (fun x y => neg (g x y)) := by
  intro j J
  obtain ⟨i,I⟩ := H j J
  exact ⟨i,fun x y WX WY C =>
    let H := I x y WX WY C
    ⟨fun E => H.2 (OrientedCut.reflected.mp E),fun E => H.1 (OrientedCut.reflected.mp E)⟩⟩

private theorem mulAN {f g u v : F} (A : AN a b X f g) (B : AN a b X u v)
    (G : Control g a b) (U : Control u a b) :
    AN a b X (fun x y => M (f x y) (u x y)) (fun x y => M (g x y) (v x y)) := by
  obtain ⟨p,P,K⟩ := G.bound
  obtain ⟨q,Q,L⟩ := U.bound
  intro j J
  have R := mulPos (positive 1) J
  obtain ⟨i,I⟩ := A ((2*j)*q) (mulPos R Q)
  obtain ⟨s,S⟩ := B ((2*j)*p) (mulPos R P)
  exact ⟨max i s,fun x y WX WY C =>
    FiniteProductModulus.bounded_product_near J (K _ _ WX WY) (L _ _ WX WY)
      (I x y WX WY (cut (Nat.le_max_left ..) C)) (S x y WX WY (cut (Nat.le_max_right ..) C))⟩

inductive Pair (a b : Value) (X : Family) : L → L → Prop where
  | nil : Pair a b X (fun _ _ => []) (fun _ _ => [])
  | cons {f g : F} {A B : L} :
      Control f a b → Control g a b → AN a b X f g → Pair a b X A B →
      Pair a b X (fun x y => f x y :: A x y) (fun x y => g x y :: B x y)

private theorem leftC {A B : L} (H : Pair a b X A B) : ListControl a b A := by
  induction H with
  | nil => exact .nil
  | cons f _ _ _ ih => exact .cons f ih

private theorem rightC {A B : L} (H : Pair a b X A B) : ListControl a b B := by
  induction H with
  | nil => exact .nil
  | cons _ g _ _ ih => exact .cons g ih

private theorem refPair {A : L} (H : ListControl a b A) : Pair a b X A A := by
  induction H with
  | nil => exact .nil
  | cons c _ ih => exact .cons c c (refl _) ih

private theorem leadAN {A B : L} (H : Pair a b X A B) :
    AN a b X (fun x y => head (A x y)) (fun x y => head (B x y)) := by
  cases H with
  | nil => exact refl _
  | cons _ _ H _ => exact H

private theorem tailPair {A B : L} (H : Pair a b X A B) :
    Pair a b X (fun x y => (A x y).tail) (fun x y => (B x y).tail) := by
  cases H with
  | nil => exact .nil
  | cons _ _ _ H => exact H

private theorem scalePair {A B : L} {f g : F} (H : Pair a b X A B)
    (FC : Control f a b) (GC : Control g a b) (T : AN a b X f g) :
    Pair a b X (fun x y => PolynomialIntegralScalar.coefficients (f x y) (A x y))
      (fun x y => PolynomialIntegralScalar.coefficients (g x y) (B x y)) := by
  induction H with
  | nil => exact .nil
  | cons U V H _ ih => exact .cons (U.product FC) (V.product GC) (mulAN H T V FC) ih

private theorem mergePair {A B C D : L} (AB : Pair a b X A B) (CD : Pair a b X C D) :
    Pair a b X (fun x y => PolynomialIntegralLinearity.merge (A x y) (C x y))
      (fun x y => PolynomialIntegralLinearity.merge (B x y) (D x y)) := by
  induction AB generalizing C D with
  | nil => simpa only [PolynomialIntegralLinearity.merge] using CD
  | cons f g H T ih =>
    cases CD with
    | nil => exact .cons f g H T
    | cons u v W E => exact .cons (f.sum u) (g.sum v) (addAN H W) (ih E)

private theorem residualPair {A B C D : L} (AB : Pair a b X A B) (CD : Pair a b X C D) (j : Nat) :
    Pair a b X (fun x y => residual (A x y) j (C x y))
      (fun x y => residual (B x y) j (D x y)) := by
  induction j generalizing C D with
  | zero => exact CD
  | succ j ih =>
    exact ih (mergePair (scalePair (tailPair CD) (ControlledQuotientJets0050.leading (leftC AB)) (ControlledQuotientJets0050.leading (rightC AB)) (leadAN AB))
      (scalePair (tailPair AB) (ControlledQuotientJets0050.leading (leftC CD)).reflect (ControlledQuotientJets0050.leading (rightC CD)).reflect (negAN (leadAN CD))))


private def mask : Nat → List Value → List Value
  | 0, A => A
  | _+1, [] => []
  | j+1, _::A => atom 0 :: mask j A

private theorem maskedSlots (A : List Value) (j : Nat) :
    (∀ i, i<j → (LaurentNumeratorOrder0130.slot (mask j A) i).v=0) ∧
      LaurentNumeratorOrder0130.slot (mask j A) j = LaurentNumeratorOrder0130.slot A j := by
  induction j generalizing A with
  | zero => exact ⟨fun _ I => False.elim (Nat.not_lt_zero _ I),rfl⟩
  | succ j ih =>
    cases A with
    | nil =>
      constructor
      · intro i _; cases i <;> rfl
      · rfl
    | cons a A =>
      refine ⟨fun i I => ?_,(ih A).2⟩
      cases i with
      | zero => rfl
      | succ i => exact (ih A).1 i (Nat.lt_of_succ_lt_succ I)

private theorem maskPair {A : L} (C : ListControl a b A) (j : Nat)
    (Z : ∀ i, i<j → AN a b X (fun x y => LaurentNumeratorOrder0130.slot (A x y) i) (fun _ _ => atom 0)) :
    Pair a b X A (fun x y => mask j (A x y)) := by
  induction j generalizing A with
  | zero => exact refPair C
  | succ j ih =>
    cases C with
    | nil => exact .nil
    | cons c cs =>
      have K : Control (fun _ _ => atom 0) a b :=
        ControlledQuotientJets0050.leading (ListControl.nil (a:=a) (b:=b))
      exact .cons c K (Z 0 (Nat.zero_lt_succ _))
        (ih cs (fun i I => Z (i+1) (Nat.succ_lt_succ I)))

private theorem slotAlias (p : Row) (x : Value) (j : Nat) :
    LaurentNumeratorOrder0130.slot (slots p 0 x) j = head (slots p j x) := by
  unfold LaurentNumeratorOrder0130.slot slots PolynomialIntegralScalar.coefficients
  simp [List.map_drop]

private theorem slotRoot (p : Row) (j : Nat)
    (Z : NamedRootUniquenessInterface2225.RootAt
      (MasonGuardBezout.intRow (SymbolicShift0000.slot p.num j)) a b X) :
    AN a b X (fun x _ => LaurentNumeratorOrder0130.slot (slots p 0 x) j) (fun _ _ => atom 0) := by
  let s := SymbolicLeadingReceipt0000.stockSlot p j
  let t := MasonGuardBezout.intRow (SymbolicShift0000.slot p.num j)
  let c := MasonGuardPacket.inverseStock s
  have P := (FiniteScalarModulus.major_bounds c).1
  have B := (FiniteScalarModulus.major_bounds c).2
  intro k K
  have KP := mulPos (mulPos (positive 1) K) P
  obtain ⟨i,I⟩ := NamedMultiplicity2315.zeroTail Z.2 KP
  refine ⟨i,fun x y WX WY CX => ?_⟩
  have A := I (MasonGuardRational.read t x) ⟨i,Nat.le_refl _,x,WX,CX,rfl⟩
  have A' := MarginScaleTransfer.zero_near.mpr A
  have self := CanonicalSecant.same_near
    (mulPos (mulPos (positive 1) K) (positive 0)) (x:=c) (y:=c) rfl
  have B0 : FiniteIntervalBounds.Bounded 1 (atom 0) := ⟨by decide,by decide⟩
  have V := FiniteProductModulus.bounded_product_near K B0 B ⟨A'.2,A'.1⟩ self
  have W : Same (LaurentNumeratorOrder0130.slot (slots p 0 x) j) (M (MasonGuardRational.read t x) c) := by
    rw [slotAlias]
    apply AdjacentSplice.same_trans (ControlledQuotientJets0050.denominatorHead p j x)
    apply AdjacentSplice.same_trans (NamedLeadingBivariate0010.diagonal p j x)
    apply AdjacentSplice.same_trans (MasonGuardPacket.readPacket s x)
    simp [s,t,c,SymbolicLeadingReceipt0000.stockSlot,MasonGuardRational.read,MasonGuardBezout.intRow,
      MasonGuardPacket.inverseStock,AdjacentSplice.Same,RealLinear.mul,Int.mul_comm,Int.mul_assoc,Int.mul_left_comm]
  have W0 : Same (atom 0) (M (atom 0) c) := by simp [AdjacentSplice.Same,RealLinear.mul,atom]
  exact ⟨fun S => V.1 (GaugeReplay.carrySep W W0 S),fun S => V.2 (GaugeReplay.carrySep W0 W S)⟩


open TaylorRemainderLimit0100 (coefficientName)
open NamedRootUniquenessInterface2225 (RootAt)
open SymbolicLeadingReceipt0000 (stockSlot)
open MasonGuardBezout (intRow)
open SymbolicShift0000 (slot)
open HigherQuotientRemainder0050 (coefficient)
open RationalShiftFactor0000 (power)
open RationalProgram (inv Away)

private theorem powerEq (v : Value) (i : Nat) : SquarefreeGuardTransfer.power v i = power v i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (M v) ih

private theorem nz {v : Value} {n : Int} (A : Away n v) : v.v≠0 := by
  intro K
  have V := v.pos
  rcases A with A|A <;> simp only [K,Int.neg_zero,Int.mul_zero] at A <;> omega

theorem leading (p q : Row) (l k : Nat) {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (HX : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (Z : ∀ i, i<l → RootAt (intRow (slot p.num i)) a b X) :
    Agree (coefficientName p q 0 k l a b X) (coefficientName p q l k 0 a b X) := by
  have AC := ControlledQuotientJets0050.slotControl (a:=a) (b:=b) p 0
  have BC := ControlledQuotientJets0050.slotControl (a:=a) (b:=b) q k
  have P := residualPair (refPair (X:=X) BC)
    (maskPair AC l (fun i I => slotRoot p i (Z i I))) l
  let s := SquarefreeGuardTransfer.scalePower n (l+1)
  have bound (x : Value) (W : InWindow x a b) :
      0<s ∧ Away s (power (head (slots q k x)) (l+1)) := by
    have V := BernsteinNamedFTC2145.transfer N G x W
    have H := AdjacentSplice.same_trans (ControlledQuotientJets0050.denominatorHead q k x)
      (NamedLeadingBivariate0010.diagonal q k x)
    simpa only [powerEq] using SquarefreeGuardTransfer.power_guard N (SquarefreeGuardTransfer.same_away N H.symm V) (l+1)
  obtain ⟨z,L,W,C⟩ := NamedContinuity.approximate O HX (positive 0)
  have SP := (bound z ⟨L,W⟩).1
  obtain ⟨LS,LC⟩ := ControlledQuotientJets0050.completed p q 0 k l N O HX G
  obtain ⟨RS,RC⟩ := ControlledQuotientJets0050.completed p q l k 0 N O HX G
  apply (RelationalTail.same_iff LS RS LC RC).mpr
  apply (JoinAudit.close_iff LS RS LC RC).mp
  intro i j J
  obtain ⟨d,D⟩ := leadAN P (j*s) (mulPos J SP)
  let t := max i d
  obtain ⟨x,U,V,CX⟩ := NamedContinuity.approximate O HX (positive t)
  have XW : InWindow x a b := ⟨U,V⟩
  let A := slots p 0 x
  let B := slots q k x
  let I := inv (power (head B) (l+1))
  have HC := D x x XW XW (cut (Nat.le_max_right ..) CX)
  have W := RateContinuity.pull J (RealLinear.slope (head (residual B l A))
      (head (residual B l (mask l A))) I) (RationalProgram.inv_box SP (bound x XW).2) HC
  have guard : (head B).v≠0 := by
    intro Z
    have E : (power (head B) (l+1)).v=0 := by
      simp [power,RealLinear.mul,Z]
    exact nz (bound x XW).2 E
  have T := LaurentNumeratorOrder0130.firstCoeff B (mask l A) l (maskedSlots A l).1 guard
  rw [(maskedSlots A l).2,slotAlias p x l] at T
  have P1 : Same (power (head B) 1) (head B) := by
    simp [power,Same,RealLinear.mul,atom]
  have T' : Same (coefficient B (mask l A) l) (coefficient B (slots p l x) 0) :=
    AdjacentSplice.same_trans T (CubicTiltFTC.prod rfl (WindowPacket.inv_same P1.symm))
  have late (f : F) : Late (NamedBivariatePolynomial0030.evaluate a b f X X) i (f x x) :=
    ⟨t,Nat.le_max_left ..,x,x,XW,XW,CX,CX,rfl⟩
  exact ⟨_,_,late _,late _,fun S => W.1 (GaugeReplay.carrySep rfl T'.symm S),
    fun S => W.2 (GaugeReplay.carrySep T'.symm rfl S)⟩

theorem leadingFromOrder (p q : Row) (l k : Nat) {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (HX : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (Z : IntrinsicRootOrder2320.OrderAt p a b X l) :
    Agree (coefficientName p q 0 k l a b X) (coefficientName p q l k 0 a b X) :=
  leading p q l k N O HX G (SymbolicShift0000.atNamedRoot p l Z).1


theorem zeroFirst (p q : Row) (i k : Nat) {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (HX : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (Z : RootAt (intRow (slot p.num i)) a b X) :
    Agree (coefficientName p q i k 0 a b X) (constant (atom 0)) := by
  obtain ⟨LS,LC⟩ := ControlledQuotientJets0050.completed p q i k 0 N O HX G
  have R (j : Nat) : Late (constant (atom 0)) j (atom 0) := ⟨j,Nat.le_refl _,rfl⟩
  have RS : Supply (constant (atom 0)) := fun j => ⟨_,R j⟩
  have RC := (BernsteinLocalMargin2140.rationalCenter (a:=atom 0) (b:=atom 0) (x:=atom 0)
    ⟨SignedOrderCore.refl _,SignedOrderCore.refl _⟩).2.1
  apply (RelationalTail.same_iff LS RS LC RC).mpr
  apply (JoinAudit.close_iff LS RS LC RC).mp
  intro s j J
  obtain ⟨d,D⟩ := slotRoot p i Z (j*n) (mulPos J N)
  let t := max s d
  obtain ⟨x,U,V,CX⟩ := NamedContinuity.approximate O HX (positive t)
  have WX : InWindow x a b := ⟨U,V⟩
  have T := D x x WX WX (cut (Nat.le_max_right ..) CX)
  change Near (j*n) (LaurentNumeratorOrder0130.slot (slots p 0 x) i) (atom 0) at T
  rw [show LaurentNumeratorOrder0130.slot (slots p 0 x) i = head (slots p i x) from slotAlias p x i] at T
  let u := power (head (slots q k x)) 1
  have P : Same u (FiniteHornerModulus.eval x (MasonGuardPacket.coefficients (stockSlot q k))) := by
    apply AdjacentSplice.same_trans _ (AdjacentSplice.same_trans
      (ControlledQuotientJets0050.denominatorHead q k x) (NamedLeadingBivariate0010.diagonal q k x))
    simp [u,power,Same,RealLinear.mul,atom]
  have B := SquarefreeGuardTransfer.same_away N P.symm (BernsteinNamedFTC2145.transfer N G x WX)
  have A := RateContinuity.pull J (RealLinear.slope (head (slots p i x)) (atom 0) (inv u))
    (RationalProgram.inv_box N B) T
  have E0 : Same (atom 0) (M (atom 0) (inv u)) := by simp [Same,RealLinear.mul,atom]
  refine ⟨_,_,⟨t,Nat.le_max_left ..,x,x,WX,WX,CX,CX,rfl⟩,R s,?_⟩
  exact ⟨fun S => A.1 (GaugeReplay.carrySep rfl E0 S),fun S => A.2 (GaugeReplay.carrySep E0 rfl S)⟩

theorem lowerVanish (p q : Row) (l k : Nat) {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (HX : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (Z : IntrinsicRootOrder2320.OrderAt p a b X l) :
    ∀ i, i<l → Agree (coefficientName p q 0 k i a b X) (constant (atom 0)) := by
  have A := (SymbolicShift0000.atNamedRoot p l Z).1
  intro i I
  exact NamedGraph.trans (ControlledQuotientJets0050.completed p q i k 0 N O HX G).1
    (leading p q i k N O HX G (fun j J => A j (Nat.lt_trans J I)))
    (zeroFirst p q i k N O HX G (A i I))

#print axioms leadingFromOrder
#print axioms lowerVanish
end CoefficientPole.CompletedNumeratorOrder0130
