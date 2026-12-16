import SymbolicResidual0015
import SquarefreeGuardTransfer1900
set_option autoImplicit false
namespace CoefficientPole.LaurentTwoMargin0125
open ModulusZone (Value)
open MovingWindow (atom)
open RationalProgram (Away)
open FiniteIntervalBounds (Bounded)
open EndpointMotion (add)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open SymbolicResidual0015 (disp residual)
open NamedLeadingBivariate0010 (suffix)
open RationalShiftFactor0000 (power)
local notation "M" => RealLinear.mul

/-- Half of the protected lower margin may be spent on a signed remainder. -/
theorem spend {n : Int} {u e : Value} (H : Away n u)
    (E : Bounded 1 (M (atom (2*n)) e)) : Away (2*n) (add e u) := by
  obtain ⟨EL,EU⟩ := RationalProgram.box.mp E
  change -(1*(1*e.d)) ≤ (2*n)*e.v at EL
  change (2*n)*e.v ≤ 1*(1*e.d) at EU
  rw [Int.one_mul,Int.one_mul] at EL
  rw [Int.one_mul,Int.one_mul] at EU
  have P := Int.le_of_lt u.pos
  have Q := Int.le_of_lt e.pos
  have R := Int.mul_le_mul_of_nonneg_right EL P
  have S := Int.mul_le_mul_of_nonneg_right EU P
  change e.d*u.d ≤ (2*n)*(e.v*u.d+u.v*e.d) ∨
    e.d*u.d ≤ (2*n)*(-(e.v*u.d+u.v*e.d))
  rw [Int.neg_mul] at R
  have RR : -(e.d*u.d) ≤ 2*(n*(e.v*u.d)) := by
    rwa [←Int.mul_assoc, ←Int.mul_assoc]
  have SS : 2*(n*(e.v*u.d)) ≤ e.d*u.d := by
    rwa [←Int.mul_assoc, ←Int.mul_assoc]
  have C : e.d*u.d=u.d*e.d := Int.mul_comm ..
  rcases H with U|U
  · left
    have T := Int.mul_le_mul_of_nonneg_right U Q
    rw [Int.mul_assoc] at T
    rw [Int.mul_assoc,Int.mul_add]
    omega
  · right
    have T := Int.mul_le_mul_of_nonneg_right U Q
    rw [Int.mul_neg,Int.neg_mul,Int.mul_assoc] at T
    rw [Int.mul_assoc,Int.mul_neg,Int.mul_add]
    omega

theorem readAway (q : Row) (k : Nat) (x y : Value) {n m : Int}
    (N : 0<n) (P : 0<m) (H : Away n (power (disp x y) k))
    (G : Away m (suffix q k x y))
    (R : Bounded 1 (M (atom (2*(n*m))) (residual q k x y))) :
    Away (2*(n*m)) (read q y) := by
  have T := SquarefreeGuardTransfer.away_product N P H G
  have K := spend T R
  exact SquarefreeGuardTransfer.same_away (Int.mul_pos (by decide) (Int.mul_pos N P))
    (SymbolicResidual0015.decompose q k x y).symm K

theorem readAwayNot (q : Row) (k : Nat) (x y : Value) {n m : Int}
    (N : 0<n) (P : 0<m) (H : Away n (power (disp x y) k))
    (G : Away m (suffix q k x y))
    (R : ¬Away (2*(n*m)) (residual q k x y)) :
    Away (2*(n*m)) (read q y) := by
  apply readAway q k x y N P H G
  apply RationalProgram.box.mpr
  let e := residual q k x y
  change ¬(e.d≤(2*(n*m))*e.v ∨ e.d≤(2*(n*m))*(-e.v)) at R
  change -(1*(1*e.d)) ≤ (2*(n*m))*e.v ∧ (2*(n*m))*e.v ≤ 1*(1*e.d)
  have U : ¬e.d≤(2*(n*m))*e.v := fun G => R (.inl G)
  have V : ¬e.d≤(2*(n*m))*(-e.v) := fun G => R (.inr G)
  rw [Int.mul_neg] at V
  exact ⟨by omega,by omega⟩

/-- Without a perturbation bound even the maximum initial unit margin
    can be cancelled by the residual. -/
theorem cancellationTest :
    Away 1 (atom 1) ∧ ¬Away 2 (add (atom (-1)) (atom 1)) :=
  ⟨Or.inl (by decide), fun H => (show ¬((1:Int)≤0 ∨ (1:Int)≤0) by decide) H⟩

/-- At the allowed error boundary the weakened guard can be attained. -/
theorem sharpTest :
    let e : Value := ⟨-1,2,by decide⟩
    Away 1 (atom 1) ∧ Bounded 1 (M (atom 2) e) ∧
    Away 2 (add e (atom 1)) ∧ ¬Away 1 (add e (atom 1)) := by
  refine ⟨.inl (by decide), RationalProgram.box.mpr ⟨by decide,by decide⟩, .inl (by decide),?_⟩
  intro H
  exact (show ¬((2:Int)≤1 ∨ (2:Int)≤-1) by decide) H

#print axioms spend
#print axioms readAway
#print axioms readAwayNot
#print axioms sharpTest
#print axioms cancellationTest
end CoefficientPole.LaurentTwoMargin0125
