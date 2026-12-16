import NamedSynchronizedLeading0020
set_option autoImplicit false
namespace CoefficientPole.FixedPoleReading0025
open ModulusZone (Value)
open MovingWindow (atom Near)
open EndpointMotion (add)
open OrientedCut (neg)
open FiniteQuotientModulus (Control)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Late)
open NamedGraph (constant Agree)
open NamedContinuity (Center join clip reverse close_of_agree)
open MetricChart (Close)
open WindowOscillation (InWindow)
open MasonGuardRational (read)
open SymbolicResidual0015 (disp)
open RationalShiftFactor0000 (power)
open NamedSynchronized0020 (normalized)
open SignedOrderCore (positive mulPos oneRep)
local notation "M" => RealLinear.mul
variable {a b : Value} {X Y : Family}

private theorem fixed (c : Value) : Control (fun _ _ => c) a b := by
  have B := FiniteScalarModulus.major_bounds c
  refine ⟨⟨_,B.1,fun _ _ _ _ => B.2⟩,?_⟩
  intro j J
  have H : ¬RelationalTail.Sep j c c :=
    fun e => SignedOrderCore.noLt (SignedOrderCore.refl _) (RelationalTail.pos J e)
  exact ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ => ⟨H,H⟩⟩

private theorem fst : Control (fun x _ => x) a b := by
  obtain ⟨N,P,B⟩ := CubicTiltFTC.major a b
  exact ⟨⟨N,P,fun x _ W _ => B x W⟩,fun j J => ⟨j,J,fun _ _ _ _ _ _ _ _ H _ => H⟩⟩

theorem control (p q : Row) (k : Nat) (y : Value) :
    NamedQuotient.Controlled (fun x => normalized p q k x y) a b := by
  have D : Control (fun x _ => disp x y) a b := (fixed y).sum fst.reflect
  have P (i : Nat) : Control (fun x _ => power (disp x y) i) a b := by
    induction i with
    | zero => exact fixed (atom 1)
    | succ i ih => exact D.product ih
  exact (P k).product (fixed _)

def name (p q : Row) (k : Nat) (y a b : Value) (X : Family) : Family :=
  NamedQuotient.name a b (fun x => normalized p q k x y) X

/-- The normalization exponent and quotient are carried exactly. This is
    convergence as the center approximation improves with evaluation point
    y fixed. Nonzero stock keeps the guarded reading on its actual domain;
    convergence of the totalized expression itself holds without this. -/
theorem complete (p q : Row) (k : Nat) (y : Value) (D : (read q y).v≠0)
    (O : WindowSlope.le a b) (H : Center a b X) :
    (read q y).v≠0 ∧ Supply (name p q k y a b X) ∧ Cauchy (name p q k y a b X) :=
  ⟨D,NamedQuotient.supply O H _,NamedQuotient.cauchy (control p q k y) H.1⟩

private theorem comparison {F : Value → Value} (C : NamedQuotient.Controlled F a b)
    (S : Supply X) (T : Supply Y) (A : Agree X Y) :
    RelationalTail.Below (NamedQuotient.name a b F X) (NamedQuotient.name a b F Y) := by
  intro j J
  obtain ⟨m,P,U⟩ := C.near j J
  have P2 : 0 < 2*m := mulPos (positive 1) P
  have P4 : 0 < 2*(2*m) := mulPos (positive 1) P2
  obtain ⟨i,I⟩ := oneRep P4
  change 2*(2*m)=Int.ofNat i+1 at I
  refine ⟨i,?_⟩
  rintro _ _ ⟨r,R,x,Wx,Fx,rfl⟩ ⟨s,V,y,Wy,Fy,rfl⟩
  have R' := clip P4 (by rw [I]; exact Int.add_le_add_right (Int.ofNat_le.mpr R) _) Fx
  have V' := clip P4 (by rw [I]; exact Int.add_le_add_right (Int.ofNat_le.mpr V) _) Fy
  have K := join T (close_of_agree A P4) V'
  have L := join S (reverse (clip P2 (by
    have E : (0:Int)≤2*m := Int.le_of_lt P2
    omega) R')) K
  obtain ⟨l,L⟩ := L
  have E := L x y ⟨l,Nat.le_refl _,rfl⟩ ⟨l,Nat.le_refl _,rfl⟩
  exact (U x x y y Wx Wx Wy Wy E E).2

/-- The fixed-y completion does not depend on the choice of equivalent
    center name. It does not assert that the limit as y moves exists. -/
theorem centerAgree (p q : Row) (k : Nat) (y : Value)
    (H : Center a b X) (K : Center a b Y) (A : Agree X Y) :
    Agree (name p q k y a b X) (name p q k y a b Y) :=
  ⟨comparison (control p q k y) H.1 K.1 A,
    comparison (control p q k y) K.1 H.1 ⟨A.2,A.1⟩⟩

#print axioms control
#print axioms complete
#print axioms centerAgree
end CoefficientPole.FixedPoleReading0025
