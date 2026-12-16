
import RationalCoordinate0330
import QuotientMeshResult
set_option autoImplicit false
namespace CoefficientPole.RationalCoordinateDerivativeGuard0330
open ModulusZone (Value)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open CutAudit (lt)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open SignedOrderCore (mulPos oneRep)
open RelationalTail (Sep Supply)
open OrdinaryTag (ordinary Sum)
open RationalCoordinate0330 (slope jacobian Guard control exact diagonal)
open HornerQuotientSecant0200 (value)
open PolynomialSecantRate0325 (LowerGuard UpperGuard)
open GaugeReplay (carryLe)
local notation "M" => RealLinear.mul

theorem jacobianSame (A B : List Value) {x y : Value} (E : Same x y) :
    Same (jacobian A B x) (jacobian A B y) := by
  have P := HornerPacket.eval_same A E
  have Q := HornerPacket.eval_same B E
  have D := HornerPacket.eval_same (FiniteHornerDerivative.derivative A) E
  have F := HornerPacket.eval_same (FiniteHornerDerivative.derivative B) E
  exact CubicTiltFTC.prod (GaugeReplay.carryAdd (CubicTiltFTC.prod D Q)
    (WindowPacket.neg_same (CubicTiltFTC.prod P F))) (WindowPacket.inv_same (CubicTiltFTC.prod Q Q))

def packet (A B : List Value) {a b : Value} (G : RationalCoordinate0330.Guard B a b) : WindowPacket.Packet a b where
  val := value A B
  sec := slope A B
  respect := RationalCoordinate0330.valueSame A B
  diagonal := fun {x y} E => same_trans (diagonal A B x) (same_trans (jacobianSame A B E) (diagonal A B y).symm)
  change := fun x y _ _ => exact A B x y
  modulus := by
    intro j J
    obtain ⟨i,I,T⟩ := (control A B G).near j J
    obtain ⟨n,N⟩ := oneRep I
    change i=Int.ofNat n+1 at N
    exact ⟨n,N ▸ T⟩

private theorem supply {x y : Value} (p : WindowPacket.Packet x y) (XY : lt x y) :
    Supply (ordinary (WindowPacket.G p) x y) :=
  OrdinaryTag.supply.mpr ⟨XY,fun x0 _ _ A B L R => ⟨x0,p.sec x0 x0,A,B,L,R,rfl⟩⟩

theorem restrict {B : List Value} {a b x y : Value} (G : RationalCoordinate0330.Guard B a b) (X : le a x) (Y : le y b) :
    RationalCoordinate0330.Guard B x y := by
  obtain ⟨n,N,H⟩ := G
  exact ⟨n,N,fun t T => H t ⟨Spike.Stack.transV X T.1,Spike.Stack.transV T.2 Y⟩⟩
private theorem scaleLe {x y u v : Value} (XY : le x y) (H : le u v) :
    le (area x y u) (area x y v) := by
  let w := AdjacentSplice.delta y x
  have P : 0≤w := Int.sub_nonneg_of_le XY
  have T := Int.mul_le_mul_of_nonneg_left H (Int.mul_nonneg P (Int.le_of_lt (Int.mul_pos y.pos x.pos)))
  change w*u.v*((y.d*x.d)*v.d)≤w*v.v*((y.d*x.d)*u.d)
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using T

private theorem reflectLe {x y u v : Value} (XY : lt x y) (H : le (area x y u) (area x y v)) :
    le u v := by
  let w := AdjacentSplice.delta y x
  have P : 0<w := Int.sub_pos_of_lt XY
  change w*u.v*((y.d*x.d)*v.d)≤w*v.v*((y.d*x.d)*u.d) at H
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos P (Int.mul_pos y.pos x.pos))
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using H

private theorem sumLe {x y u v : Value} (X : le x y) (U : le u v) : le (add x u) (add y v) := by
  have H := Spike.Stack.monotone u X
  rw [Spike.Stack.symV u x,Spike.Stack.symV u y] at H
  exact Spike.Stack.transV H (Spike.Stack.monotone y U)

private theorem sumLower {F : Value → Value → Prop} {i : Int} {x y w m : Value}
    (S : Sum F i x y w) (B : ∀ t z, le x t → le t y → F t z → le m z) : le (area x y m) w := by
  induction S with
  | leaf XY _ XT TY V => exact scaleLe (Int.le_of_lt XY) (B _ _ XT TY V)
  | @join x u y p q L R IL IR =>
    have XU := Int.le_of_lt (OrdinaryTag.positive_span L)
    have UY := Int.le_of_lt (OrdinaryTag.positive_span R)
    exact carryLe (GaugeLedger.telescope x u y m) rfl
      (sumLe (IL (fun t z XT TU V => B t z XT (Spike.Stack.transV TU UY) V))
        (IR (fun t z UT TY V => B t z (Spike.Stack.transV XU UT) TY V)))

private theorem sumUpper {F : Value → Value → Prop} {i : Int} {x y w m : Value}
    (S : Sum F i x y w) (B : ∀ t z, le x t → le t y → F t z → le z m) : le w (area x y m) := by
  induction S with
  | leaf XY _ XT TY V => exact scaleLe (Int.le_of_lt XY) (B _ _ XT TY V)
  | @join x u y p q L R IL IR =>
    have XU := Int.le_of_lt (OrdinaryTag.positive_span L)
    have UY := Int.le_of_lt (OrdinaryTag.positive_span R)
    exact carryLe rfl (GaugeLedger.telescope x u y m)
      (sumLe (IL (fun t z XT TU V => B t z XT (Spike.Stack.transV TU UY) V))
        (IR (fun t z UT TY V => B t z (Spike.Stack.transV XU UT) TY V)))

private theorem sep {x y : Value} (XY : lt x y) : Sep (x.d*y.d) x y := by
  have A : 1≤y.v*x.d-x.v*y.d := (SignedOrderCore.gap _ _).mp XY
  have T := Int.mul_le_mul_of_nonneg_left A (Int.le_of_lt (mulPos x.pos y.pos))
  rwa [Int.mul_one] at T

private theorem intervalLower {x y m : Value} (p : WindowPacket.Packet x y) (XY : lt x y)
    (B : ∀ t, le x t → le t y → le m (p.sec t t)) :
    le (area x y m) (PacketMeshExact.increment p x y) := by
  let A := area x y m
  let I := PacketMeshExact.increment p x y
  apply Int.le_of_not_gt
  intro H
  have Q := (QuotientMeshResult.ordinary (a:=x) (b:=y) p).1 (I.d*A.d) (mulPos I.pos A.pos)
  obtain ⟨n,N⟩ := Q
  obtain ⟨w,W⟩ := supply p XY n
  obtain ⟨k,_,L⟩ := W
  have D := sumLower L (fun t z XT TY E => carryLe rfl E (B t XT TY))
  exact N w I ⟨k,by assumption,L⟩ ⟨n,Nat.le_refl _,rfl⟩ (CutMesh.right (mulPos I.pos A.pos) D (sep H))

private theorem intervalUpper {x y m : Value} (p : WindowPacket.Packet x y) (XY : lt x y)
    (B : ∀ t, le x t → le t y → le (p.sec t t) m) :
    le (PacketMeshExact.increment p x y) (area x y m) := by
  let A := area x y m
  let I := PacketMeshExact.increment p x y
  apply Int.le_of_not_gt
  intro H
  have Q := (QuotientMeshResult.ordinary (a:=x) (b:=y) p).2 (A.d*I.d) (mulPos A.pos I.pos)
  obtain ⟨n,N⟩ := Q
  obtain ⟨w,W⟩ := supply p XY n
  obtain ⟨k,_,L⟩ := W
  have D := sumUpper L (fun t z XT TY E => carryLe E rfl (B t XT TY))
  exact N I w ⟨n,Nat.le_refl _,rfl⟩ ⟨k,by assumption,L⟩ (CutMesh.left (mulPos A.pos I.pos) D (sep H))


private theorem rawSame (A B : List Value) {x y u v : Value} (E : Same x u) (F : Same y v) :
    Same (HornerQuotientSecant0200.slope A B x y) (HornerQuotientSecant0200.slope A B u v) := by
  have P := HornerPacket.eval_same A E
  have Q := HornerPacket.eval_same B E
  have Q' := HornerPacket.eval_same B F
  have S := HornerPacket.secant_same A E F
  have T := HornerPacket.secant_same B E F
  exact CubicTiltFTC.prod (GaugeReplay.carryAdd (CubicTiltFTC.prod S Q)
    (WindowPacket.neg_same (CubicTiltFTC.prod P T))) (WindowPacket.inv_same (CubicTiltFTC.prod Q Q'))


theorem lower (A B : List Value) {a b m : Value} (G : RationalCoordinate0330.Guard B a b)
    (H : ∀ t, InWindow t a b → le m (jacobian A B t)) :
    ∀ x y, InWindow x a b → InWindow y a b → le m (slope A B x y) := by
  intro x y X Y
  by_cases L : lt x y
  · have X0 := restrict G X.1 Y.2
    exact reflectLe L (carryLe rfl (exact A B x y).symm
      (intervalLower (packet A B X0) L (fun t XT TY => carryLe rfl (diagonal A B t).symm
        (H t ⟨Spike.Stack.transV X.1 XT,Spike.Stack.transV TY Y.2⟩))))
  · by_cases K : lt y x
    · have X0 := restrict G Y.1 X.2
      exact reflectLe K (carryLe rfl (SignedQuotient.swap (exact A B x y)).symm
        (intervalLower (packet A B X0) K (fun t YT TX => carryLe rfl (diagonal A B t).symm
          (H t ⟨Spike.Stack.transV Y.1 YT,Spike.Stack.transV TX X.2⟩))))
    · have E : Same x y := Int.le_antisymm (Int.le_of_not_gt K) (Int.le_of_not_gt L)
      -- On an equality class in a guarded chart the rational secant is the diagonal.
      rw [RationalCoordinate0330.onChart A B G X Y]
      exact carryLe rfl (same_trans (HornerQuotientSecant0200.diagonal A B x).symm (rawSame A B rfl E)) (H x X)

theorem upper (A B : List Value) {a b m : Value} (G : RationalCoordinate0330.Guard B a b)
    (H : ∀ t, InWindow t a b → le (jacobian A B t) m) :
    ∀ x y, InWindow x a b → InWindow y a b → le (slope A B x y) m := by
  intro x y X Y
  by_cases L : lt x y
  · have X0 := restrict G X.1 Y.2
    exact reflectLe L (carryLe (exact A B x y).symm rfl
      (intervalUpper (packet A B X0) L (fun t XT TY => carryLe (diagonal A B t).symm rfl
        (H t ⟨Spike.Stack.transV X.1 XT,Spike.Stack.transV TY Y.2⟩))))
  · by_cases K : lt y x
    · have X0 := restrict G Y.1 X.2
      exact reflectLe K (carryLe (SignedQuotient.swap (exact A B x y)).symm rfl
        (intervalUpper (packet A B X0) K (fun t YT TX => carryLe (diagonal A B t).symm rfl
          (H t ⟨Spike.Stack.transV Y.1 YT,Spike.Stack.transV TX X.2⟩))))
    · have E : Same x y := Int.le_antisymm (Int.le_of_not_gt K) (Int.le_of_not_gt L)
      -- On an equality class in a guarded chart the rational secant is the diagonal.
      rw [RationalCoordinate0330.onChart A B G X Y]
      exact carryLe (same_trans (HornerQuotientSecant0200.diagonal A B x).symm (rawSame A B rfl E)) rfl (H x X)

theorem lowerGuard (A B : List Value) {a b m : Value} (G : RationalCoordinate0330.Guard B a b) (MP : 0<m.v)
    (H : ∀ t, InWindow t a b → le m (jacobian A B t)) : LowerGuard (slope A B) a b :=
  ⟨m,MP,lower A B G H⟩

theorem upperGuard (A B : List Value) {a b m : Value} (G : RationalCoordinate0330.Guard B a b) (MP : m.v<0)
    (H : ∀ t, InWindow t a b → le (jacobian A B t) m) : UpperGuard (slope A B) a b :=
  ⟨m,MP,upper A B G H⟩

#print axioms packet
#print axioms lowerGuard
#print axioms upperGuard
end CoefficientPole.RationalCoordinateDerivativeGuard0330
