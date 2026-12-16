import RationalResidualGrowth0110
set_option autoImplicit false
namespace CoefficientPole.RationalMassAutomatic0110
open ModulusZone (Value)
open FiniteIntervalBounds (Bounded)
open FiniteHornerModulus (eval)
open RationalResidualGrowth0110 (Mass readGrowth)
open HigherQuotientRemainder0050 (residual)

/-- Explicit stock, one coefficient at a time. This is a bound in the
    given representation, not a normalization-invariant norm. -/
def budget : List Value → Int
  | [] => 0
  | x::xs => (x.v.natAbs : Int)+budget xs

theorem certificate (A : List Value) : Mass A (budget A) := by
  induction A with
  | nil => exact .nil
  | cons v vs ih =>
    let c : Int := (v.v.natAbs : Int)
    have P : 0≤c := Int.ofNat_zero_le _
    have Q := Int.mul_le_mul_of_nonneg_left (show 1≤v.d by have D := v.pos; omega) P
    rw [Int.mul_one] at Q
    have R : v.v≤c := Int.le_natAbs
    have S := Int.le_natAbs (a := -v.v)
    rw [Int.natAbs_neg] at S
    change -v.v≤c at S
    apply Mass.cons P _ ih
    change -c*v.d ≤ v.v*1 ∧ v.v*1 ≤ c*v.d
    rw [Int.neg_mul, Int.mul_one]
    exact ⟨by omega,Int.le_trans R Q⟩

theorem automatic (A B : List Value) (j : Nat) (h : Value) (H : Bounded 1 h) :
    Bounded ((budget B)^j*(budget A)) (eval h (residual B j A)) :=
  readGrowth (certificate B) (certificate A) j H

#print axioms certificate
#print axioms automatic
end CoefficientPole.RationalMassAutomatic0110
