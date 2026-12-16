import SymbolicQuotientSecant0040
import GuardedNextCoefficient0040
set_option autoImplicit false
namespace CoefficientPole.NamedIncrementTransport0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowOscillation (InWindow)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateQuotientCongr0035 (TailAway)
open NamedBivariateGuard0030 (quotient)
open NamedLeadingBivariate0010 (suffix)
open SymbolicQuotientIncrement0040 (cross stock crossControl stockControl)
open SymbolicResidual0015 (disp)
open SymbolicLeadingReceipt0000 (stockSlot)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open FiniteQuotientModulus (Control)
open SignedOrderCore (positive mulPos)
local notation "M" => RealLinear.mul
variable {a b : Value} {X Y : Family} {F G K : Value → Value → Value}

def EventuallySame (a b : Value) (X Y : Family) (F G : Value → Value → Value) :=
  ∃ i : Nat, ∀ h : Nat, i≤h → ∀ x y, InWindow x a b → InWindow y a b →
    Close (Int.ofNat h+1) X (constant x) → Close (Int.ofNat h+1) Y (constant y) →
    Same (F x y) (G x y)

theorem trans (A : EventuallySame a b X Y F G) (B : EventuallySame a b X Y G K) :
    EventuallySame a b X Y F K := by
  obtain ⟨i,I⟩ := A
  obtain ⟨j,J⟩ := B
  exact ⟨max i j,fun h H x y Wx Wy Cx Cy =>
    AdjacentSplice.same_trans (I h (Nat.le_trans (Nat.le_max_left ..) H) x y Wx Wy Cx Cy)
      (J h (Nat.le_trans (Nat.le_max_right ..) H) x y Wx Wy Cx Cy)⟩

/-- The family comparison only synchronizes the witnesses within each
    reading. Arbitrary late readings may come from different pairs. -/
theorem transport (A : EventuallySame a b X Y F G) (C : Cauchy (evaluate a b G X Y)) :
    Agree (evaluate a b F X Y) (evaluate a b G X Y) := by
  obtain ⟨i,I⟩ := A
  constructor
  · intro j J
    obtain ⟨n,N⟩ := C j J
    refine ⟨max i n,?_⟩
    rintro _ v ⟨h,H,x,y,Wx,Wy,Cx,Cy,rfl⟩ V E
    have L := I h (Nat.le_trans (Nat.le_max_left ..) H) x y Wx Wy Cx Cy
    exact N _ _ ⟨h,Nat.le_trans (Nat.le_max_right ..) H,x,y,Wx,Wy,Cx,Cy,rfl⟩
      (lower_cutoff (Nat.le_max_right ..) V) (GaugeReplay.carrySep rfl L E)
  · intro j J
    obtain ⟨n,N⟩ := C j J
    refine ⟨max i n,?_⟩
    rintro v _ V ⟨h,H,x,y,Wx,Wy,Cx,Cy,rfl⟩ E
    have L := I h (Nat.le_trans (Nat.le_max_left ..) H) x y Wx Wy Cx Cy
    exact N _ _ (lower_cutoff (Nat.le_max_right ..) V)
      ⟨h,Nat.le_trans (Nat.le_max_right ..) H,x,y,Wx,Wy,Cx,Cy,rfl⟩ (GaugeReplay.carrySep L rfl E)

def increment (p q : Row) (l k : Nat) (x y : Value) : Value :=
  add (quotient (suffix p l) (suffix q k) x y)
    (neg (quotient (suffix p l) (suffix q k) x x))

def timesSecant (p q : Row) (l k : Nat) (x y : Value) : Value :=
  M (disp x y) (quotient (cross p q l k) (stock q k) x y)

private theorem awayNonzero {w : Value} {n : Int} (N : 0<n) (A : RationalProgram.Away n w) :
    w.v ≠ 0 := by
  intro Z
  have P := (SquarefreeGuardTransfer.away_mag N).mp A
  simp [Z,SquarefreeGuardTransfer.mag] at P
  exact Int.not_le_of_gt w.pos P

theorem exactEventual (p q : Row) (l k : Nat) {n : Int} (N : 0<n)
    (A : TailAway (stock q k) a b X Y n) :
    EventuallySame a b X Y (increment p q l k) (timesSecant p q l k) := by
  obtain ⟨i,I⟩ := A
  refine ⟨i,fun h H x y Wx Wy Cx Cy => ?_⟩
  have P := awayNonzero N (I (stock q k x y) ⟨h,H,x,y,Wx,Wy,Cx,Cy,rfl⟩)
  have B : (suffix q k x y).v≠0 := fun Z => P (show (suffix q k x y).v*(suffix q k x x).v=0 from by rw [Z,Int.zero_mul])
  have D : (suffix q k x x).v≠0 := fun Z => P (show (suffix q k x y).v*(suffix q k x x).v=0 from by rw [Z,Int.mul_zero])
  exact SymbolicQuotientSecant0040.exactChange p q l k x y B D

theorem dispControl : Control disp a b := by
  obtain ⟨N,P,B⟩ := CubicTiltFTC.major a b
  have L : Control (fun x _ => x) a b :=
    ⟨⟨N,P,fun x _ W _ => B x W⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ T _ => T⟩⟩
  exact L.flip.sum L.reflect

theorem completedIdentity (p q : Row) (l k : Nat) (O : WindowSlope.le a b)
    (HX : Center a b X) (HY : Center a b Y) {n : Int} (N : 0<n)
    (A : TailAway (stock q k) a b X Y n) :
    let U := evaluate a b (increment p q l k) X Y
    let V := evaluate a b (timesSecant p q l k) X Y
    Supply U ∧ Supply V ∧ Cauchy U ∧ Cauchy V ∧ Agree U V := by
  let C := quotient (fun x y => M (disp x y) (cross p q l k x y)) (stock q k)
  obtain ⟨S,CC⟩ := NamedBivariateGuard0030.completion O HX HY
    (dispControl.product (crossControl p q l k)) (stockControl q k) N A
  have H : EventuallySame a b X Y (timesSecant p q l k) C :=
    ⟨0,fun _ _ _ _ _ _ _ _ => by simp [C,timesSecant,quotient,Same,RealLinear.mul,Int.mul_assoc]⟩
  have G := transport H CC
  have E := transport (trans (exactEventual p q l k N A) H) CC
  exact ⟨NamedBivariatePolynomial0030.supply O HX HY,NamedBivariatePolynomial0030.supply O HX HY,
    (NamedGraph.trans S E ⟨E.2,E.1⟩).1,(NamedGraph.trans S G ⟨G.2,G.1⟩).1,
    NamedGraph.trans S E ⟨G.2,G.1⟩⟩

theorem nearCenterIdentity (p q : Row) (l k : Nat) (O : WindowSlope.le a b)
    (HX : Center a b X) {n : Int} (N : 0<n)
    (A : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Agree (evaluate a b (increment p q l k) X Y) (evaluate a b (timesSecant p q l k) X Y) := by
  obtain ⟨m,P,T⟩ := GuardedNextCoefficient0040.stockGuard q k N O HX A
  have N2 := mulPos (positive 1) N
  have N4 := mulPos (positive 1) N2
  exact ⟨m,P,fun Y HY C => (completedIdentity p q l k O HX HY (mulPos N4 N2) (T Y HY C)).2.2.2.2⟩

#print axioms transport
#print axioms completedIdentity
#print axioms nearCenterIdentity
end CoefficientPole.NamedIncrementTransport0045
