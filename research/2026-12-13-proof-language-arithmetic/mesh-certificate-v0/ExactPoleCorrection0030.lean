import ReciprocalCorrectionNear0020
import NamedSynchronized0020
set_option autoImplicit false
namespace CoefficientPole.ExactPoleCorrection0030
open ModulusZone (Value)
open AdjacentSplice (Same same_trans)
open RationalProgram (Away inv)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom Near)
open SquarefreeGuardTransfer (mag)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open NamedLeadingBivariate0010 (suffix leading)
open NamedSynchronized0020 (normalized)
open SymbolicResidual0015 (residual)
open MasonGuardPacket (coefficients)
open FiniteHornerModulus (eval)
local notation:70 a " ⊗ " b => RealLinear.mul a b

private theorem stocks {s z c w : Value} (H : Same (add (s ⊗ z) c) (s ⊗ w)) :
    s.v*(w.v*z.d-z.v*w.d)*c.d=c.v*s.d*(z.d*w.d) := by
  change (s.v*z.v*c.d+c.v*(s.d*z.d))*(s.d*w.d) =
    (s.v*w.v)*((s.d*z.d)*c.d) at H
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt s.pos)
  have L : s.d*(s.v*(w.v*z.d-z.v*w.d)*c.d)=
      (s.v*w.v)*((s.d*z.d)*c.d)-(s.v*z.v*c.d)*(s.d*w.d) := by
    simp only [Int.mul_sub,Int.sub_mul]
    congr 1 <;> ac_rfl
  have R : s.d*(c.v*s.d*(z.d*w.d))=(c.v*(s.d*z.d))*(s.d*w.d) := by ac_rfl
  rw [L,R,←H,Int.add_mul,Int.add_comm ((s.v*z.v*c.d)*(s.d*w.d)),Int.add_sub_cancel]

/-- Exact correction as a quotient, not just an inequality or a limit. -/
theorem correction {s z c w : Value} (H : Same (add (s ⊗ z) c) (s ⊗ w)) (S : s.v≠0) :
    Same (add w (neg z)) (c ⊗ inv s) := by
  let e := add w (neg z)
  have A : Same (e ⊗ s) (atom 1 ⊗ c) := by
    change (w.v*z.d + -z.v*w.d)*s.v*(1*c.d)=1*c.v*((w.d*z.d)*s.d)
    rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.one_mul,Int.one_mul,Int.mul_comm _ s.v]
    exact (stocks H).trans (by ac_rfl)
  have B := RationalCancellationRead2330.quotientSame e (atom 1) c s
    (show (1:Int)≠0 by decide) S A
  have U : Same e (e ⊗ inv (atom 1)) := by
    change e.v*(e.d*1)=e.v*1*e.d
    simp
  exact same_trans U B

theorem exactAt (p q : Row) (k : Nat) (x y : Value)
    (D : (read q y).v≠0) (B : (suffix q k x y).v≠0) :
    Same (add (NamedLeadingBivariate0010.leading p q k x y) (neg (normalized p q k x y)))
      ((eval y (coefficients p) ⊗ residual q k x y) ⊗ inv (read q y ⊗ suffix q k x y)) :=
  correction (SymbolicResidual0015.crossCorrection p q k x y D B) (Int.mul_ne_zero D B)

/-- Uniform bounds for both inverse denominators remove any dependence on
    the numerator stock of the raw denominator in this sufficient precision rule. -/
theorem fromTwoMargins {d b n r z w : Value} {j L k h : Int}
    (J : 0<j) (L0 : 0<L) (K : 0<k) (P : 0<h)
    (N : mag n.v≤L*n.d) (D : Away h d) (B : Away k b)
    (R : ¬Away (((j*L*k)*h)) r)
    (E : Same (add ((d ⊗ b) ⊗ z) (n ⊗ r)) ((d ⊗ b) ⊗ w)) : Near j z w := by
  have A := (SquarefreeGuardTransfer.away_mag P).mp D
  have T := Int.lt_of_not_ge (fun U => R ((SquarefreeGuardTransfer.away_mag
    (Int.mul_pos (Int.mul_pos (Int.mul_pos J L0) K) P)).mpr U))
  apply ReciprocalCorrectionNear0020.near J E
  apply ReciprocalCorrectionNear0020.sufficient J L0 K N B
  have U := Int.mul_le_mul_of_nonneg_left A
    (Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (Int.mul_pos J L0) K)) (Int.ofNat_zero_le r.v.natAbs))
  calc
    _ ≤ ((j*L*k)*mag r.v)*(h*mag d.v) := U
    _ = (((j*L*k)*h)*mag r.v)*mag d.v := by ac_rfl
    _ < r.d*mag d.v := Int.mul_lt_mul_of_pos_right T
      (Int.lt_of_not_ge (fun V => Int.not_le_of_gt d.pos
        (Int.le_trans A (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt P) V))))
    _ = _ := Int.mul_comm _ _

#print axioms correction
#print axioms exactAt
#print axioms fromTwoMargins
end CoefficientPole.ExactPoleCorrection0030
