import PolynomialSecantRate0325
import QuotientMeshResult
import FiniteHornerDerivative
set_option autoImplicit false
namespace CoefficientPole.PolynomialDerivativeGuard0325
open ModulusZone (Value)
open WindowSlope (le area)
open WindowOscillation (InWindow)
open CutAudit (lt)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open SignedOrderCore (mulPos)
open RelationalTail (Sep Supply)
open OrdinaryTag (ordinary Sum)
open NamedGraph (constant)
open FiniteHornerModulus (eval)
open FiniteHornerSecant (secant)
open PolynomialSecantRate0325 (LowerGuard UpperGuard)
open GaugeReplay (carryLe)
local notation "G" => WindowPacket.G
private def pkt {a b : Value} (cs : List Value) : WindowPacket.Packet a b where
  val := fun x => eval x cs
  sec := fun x y => secant x y cs
  respect := HornerPacket.eval_same cs
  diagonal := fun H => HornerPacket.secant_same cs H H
  change := fun x y _ _ => FiniteHornerSecant.exact_change x y cs
  modulus := HornerPacket.modulus cs a b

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

private theorem supply (cs : List Value) {x y : Value} (XY : lt x y) :
    Supply (ordinary (G (pkt (a:=x) (b:=y) cs)) x y) :=
  OrdinaryTag.supply.mpr ⟨XY,fun x0 _ _ A B L R => ⟨x0,secant x0 x0 cs,A,B,L,R,rfl⟩⟩

private theorem sep {x y : Value} (XY : lt x y) : Sep (x.d*y.d) x y := by
  have A : 1≤y.v*x.d-x.v*y.d := (SignedOrderCore.gap _ _).mp XY
  have T := Int.mul_le_mul_of_nonneg_left A (Int.le_of_lt (mulPos x.pos y.pos))
  rwa [Int.mul_one] at T

private theorem intervalLower (cs : List Value) {x y m : Value} (XY : lt x y)
    (B : ∀ t, le x t → le t y → le m (secant t t cs)) :
    le (area x y m) (PacketMeshExact.increment (pkt (a:=x) (b:=y) cs) x y) := by
  let A := area x y m
  let I := PacketMeshExact.increment (pkt (a:=x) (b:=y) cs) x y
  apply Int.le_of_not_gt
  intro H
  have Q := (QuotientMeshResult.ordinary (a:=x) (b:=y) (pkt cs)).1 (I.d*A.d) (mulPos I.pos A.pos)
  obtain ⟨n,N⟩ := Q
  obtain ⟨w,W⟩ := supply cs XY n
  obtain ⟨k,_,L⟩ := W
  have D := sumLower L (fun t z XT TY E => carryLe rfl E (B t XT TY))
  exact N w I ⟨k,by assumption,L⟩ ⟨n,Nat.le_refl _,rfl⟩ (CutMesh.right (mulPos I.pos A.pos) D (sep H))

private theorem intervalUpper (cs : List Value) {x y m : Value} (XY : lt x y)
    (B : ∀ t, le x t → le t y → le (secant t t cs) m) :
    le (PacketMeshExact.increment (pkt (a:=x) (b:=y) cs) x y) (area x y m) := by
  let A := area x y m
  let I := PacketMeshExact.increment (pkt (a:=x) (b:=y) cs) x y
  apply Int.le_of_not_gt
  intro H
  have Q := (QuotientMeshResult.ordinary (a:=x) (b:=y) (pkt cs)).2 (A.d*I.d) (mulPos A.pos I.pos)
  obtain ⟨n,N⟩ := Q
  obtain ⟨w,W⟩ := supply cs XY n
  obtain ⟨k,_,L⟩ := W
  have D := sumUpper L (fun t z XT TY E => carryLe E rfl (B t XT TY))
  exact N I w ⟨n,Nat.le_refl _,rfl⟩ ⟨k,by assumption,L⟩ (CutMesh.left (mulPos A.pos I.pos) D (sep H))

/-- A certified lower bound on the polynomial derivative anywhere in the
    window yields the SAME whole-window two-point secant lower bound. -/
theorem lower (cs : List Value) {a b m : Value}
    (B : ∀ t, InWindow t a b → le m (secant t t cs)) :
    ∀ x y, InWindow x a b → InWindow y a b → le m (secant x y cs) := by
  intro x y X Y
  by_cases H : lt x y
  · exact reflectLe H (carryLe rfl (FiniteHornerSecant.exact_change x y cs).symm
      (intervalLower cs H (fun t XT TY => B t ⟨Spike.Stack.transV X.1 XT,Spike.Stack.transV TY Y.2⟩)))
  · by_cases K : lt y x
    · exact reflectLe K (carryLe rfl (SignedQuotient.swap (FiniteHornerSecant.exact_change x y cs)).symm
        (intervalLower cs K (fun t YT TX => B t ⟨Spike.Stack.transV Y.1 YT,Spike.Stack.transV TX X.2⟩)))
    · have E : Same x y := Int.le_antisymm (Int.le_of_not_gt K) (Int.le_of_not_gt H)
      exact carryLe rfl (HornerPacket.secant_same cs rfl E) (B x X)

theorem upper (cs : List Value) {a b m : Value}
    (B : ∀ t, InWindow t a b → le (secant t t cs) m) :
    ∀ x y, InWindow x a b → InWindow y a b → le (secant x y cs) m := by
  intro x y X Y
  by_cases H : lt x y
  · exact reflectLe H (carryLe (FiniteHornerSecant.exact_change x y cs).symm rfl
      (intervalUpper cs H (fun t XT TY => B t ⟨Spike.Stack.transV X.1 XT,Spike.Stack.transV TY Y.2⟩)))
  · by_cases K : lt y x
    · exact reflectLe K (carryLe (SignedQuotient.swap (FiniteHornerSecant.exact_change x y cs)).symm rfl
        (intervalUpper cs K (fun t YT TX => B t ⟨Spike.Stack.transV Y.1 YT,Spike.Stack.transV TX X.2⟩)))
    · have E : Same x y := Int.le_antisymm (Int.le_of_not_gt K) (Int.le_of_not_gt H)
      exact carryLe (HornerPacket.secant_same cs rfl E) rfl (B x X)

theorem lowerGuard (cs : List Value) {a b m : Value} (M : 0<m.v)
    (B : ∀ t, InWindow t a b → le m (eval t (FiniteHornerDerivative.derivative cs))) :
    LowerGuard (fun x y => secant x y cs) a b :=
  ⟨m,M,lower cs (fun t T => carryLe rfl (FiniteHornerDerivative.diagonal t cs).symm (B t T))⟩

theorem upperGuard (cs : List Value) {a b m : Value} (M : m.v<0)
    (B : ∀ t, InWindow t a b → le (eval t (FiniteHornerDerivative.derivative cs)) m) :
    UpperGuard (fun x y => secant x y cs) a b :=
  ⟨m,M,upper cs (fun t T => carryLe (FiniteHornerDerivative.diagonal t cs).symm rfl (B t T))⟩

#print axioms lower
#print axioms upper
#print axioms lowerGuard
#print axioms upperGuard
end CoefficientPole.PolynomialDerivativeGuard0325
