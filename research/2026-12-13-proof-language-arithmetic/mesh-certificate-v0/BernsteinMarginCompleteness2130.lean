import BernsteinEndpointAudit2130
import BernsteinDyadicEndpoint2130
import BernsteinGap2130
import BernsteinDepthBudget2130
import DirectSignedRunner2125
set_option autoImplicit false
namespace CoefficientPole.BernsteinMarginCompleteness2130
open BernsteinGeneric2035 (eval)
open BernsteinEnvelope2105 (Bound descend)
open BernsteinLeafMinimum (leafMin)
open BernsteinGap2130 (diff)

def Uniform (d : Nat) (c : Nat → Int) (m q : Int) : Prop :=
  ∀ u v : Int, 0≤u → 0≤v → 0<u+v → m*(u+v)^d ≤ q*eval c u v d

theorem mul_pow (a b : Int) (n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Int.pow_succ,ih,Int.pow_succ,Int.pow_succ]; ac_rfl

theorem power_bridge (d n : Nat) :
    ((2:Int)^n)^(d+1) = (2:Int)^n*((2:Int)^d)^n := by
  induction n with
  | zero =>
    simp only [Int.pow_zero,Int.mul_one]
    induction d with
    | zero => decide
    | succ d I => rw [Int.pow_succ,I,Int.mul_one]
  | succ n ih =>
    have A : (2:Int)^(n+1)=2^n*2 := Int.pow_succ ..
    have B : ((2:Int)^d)^(n+1)=((2:Int)^d)^n*2^d := Int.pow_succ ..
    have C : (2:Int)^(d+1)=2^d*2 := Int.pow_succ ..
    rw [B,A,mul_pow,ih,C]
    ac_rfl

theorem positive_at (d n : Nat) (c : Nat → Int) (m q D : Int)
    (Q : 0<q) (D0 : 0≤D) (L : ∀ i, i≤d → -D≤diff c i)
    (H : Uniform (d+1) c m q) (W : ((d+1:Nat):Int)*D*q < m*(2:Int)^n) :
    0<leafMin (d+1) n c := by
  let f : Int := ((2:Int)^d)^n
  have F : 0<f := Int.pow_pos (Int.pow_pos (by decide))
  have Z : 0≤f*D := Int.mul_nonneg (Int.le_of_lt F) D0
  apply BernsteinEndpointAudit2130.strict (d+1) n c (f*D) Z
  · apply BernsteinDyadicEndpoint2130.sufficient
    intro u v U V E
    have P : 0<u+v := by rw [E]; exact Int.pow_pos (by decide)
    have Y := H u v U V P
    rw [E,power_bridge] at Y
    have X := Int.mul_lt_mul_of_pos_right W F
    have R : q*(((d+1:Nat):Int)*(f*D)) < q*eval c u v (d+1) := by
      apply Int.lt_of_lt_of_le _ Y
      rw [show q*(((d+1:Nat):Int)*(f*D)) = ((d+1:Nat):Int)*D*q*f by ac_rfl]
      change _ < m*((2:Int)^n*f)
      rw [← Int.mul_assoc m]
      exact X
    exact Int.lt_of_mul_lt_mul_left R (Int.le_of_lt Q)
  · intro path E i I
    have A := (BernsteinGap2130.lowerPath path L) i (Nat.le_of_lt_succ I)
    rw [E] at A
    change -(f*D) ≤ descend (d+1) c path (i+1)-descend (d+1) c path i at A
    omega

theorem sufficient (d : Nat) (c : Nat → Int) (m q D : Int)
    (M : 0<m) (Q : 0<q) (D0 : 0≤D) (L : ∀ i, i≤d → -D≤diff c i)
    (H : Uniform (d+1) c m q) :
    0<leafMin (d+1) (BernsteinDepthBudget2130.depth (d+1) D q m) c :=
  positive_at d _ c m q D Q D0 L H (BernsteinDepthBudget2130.bound (d+1) D q m M)

def depthFor (d : Nat) (c : Nat → Int) (m q : Int) : Nat :=
  match d with
  | 0 => 0
  | j+1 => BernsteinDepthBudget2130.depth (j+1) (BernsteinEnvelope2105.cap (diff c) j) q m

theorem autoEnough (d : Nat) (c : Nat → Int) (m q : Int) (M : 0<m) (Q : 0<q)
    (H : Uniform d c m q) : 0<leafMin d (depthFor d c m q) c := by
  cases d with
  | zero =>
    have E := H 1 0 (by decide) (by decide) (by decide)
    change m*1 ≤ q*c 0 at E
    have T : 0<q*c 0 := Int.lt_of_lt_of_le M (by simpa only [Int.mul_one] using E)
    change 0<c 0
    apply Int.lt_of_not_ge
    intro N
    exact Int.not_lt.mpr (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt Q) N) T
  | succ d =>
    let D := BernsteinEnvelope2105.cap (diff c) d
    have B := BernsteinEnvelope2105.initial (diff c) d
    have K := B 0 (Nat.zero_le _)
    have Z : 0≤D := by change -D≤diff c 0 ∧ diff c 0≤D at K; omega
    exact sufficient d c m q D M Q Z (fun i I => (B i I).1) H

open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open BernsteinDirectScale2120 (degree controls)
open DirectSignedRunner2125 (run orient)

theorem rawRun (p : Row) (a b : Value) (AB : WindowSlope.le a b) (W : 0<BernsteinWindow.gap a b)
    (negative : Bool) (m q : Int) (M : 0<m) (Q : 0<q)
    (H : Uniform (degree (orient p negative)) (controls (orient p negative) a b) m q)
    (cs : List Value) :
    (run p a b AB (depthFor (degree (orient p negative)) (controls (orient p negative) a b) m q) cs).hasGuard=true := by
  apply (DirectSignedRunner2125.exactSuccess p a b AB _ cs W).mpr
  have Z := autoEnough _ _ _ _ M Q H
  cases negative
  · exact Or.inl Z
  · exact Or.inr Z

#print axioms rawRun
#print axioms sufficient
end CoefficientPole.BernsteinMarginCompleteness2130
