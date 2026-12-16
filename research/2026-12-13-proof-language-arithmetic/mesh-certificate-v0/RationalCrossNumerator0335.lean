import RationalCoordinateDerivativeGuard0330
import ReciprocalOrder0330
set_option autoImplicit false
namespace CoefficientPole.RationalCrossNumerator0335
open ModulusZone (Value)
open WindowSlope (le)
open WindowOscillation (InWindow)
open FiniteIntervalBounds (Bounded bounded_mul)
open FiniteHornerModulus (eval)
open FiniteHornerDerivative (derivative)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open RationalProgram (inv)
open RationalCoordinate0330 (jacobian slope)
open PolynomialSecantRate0325 (LowerGuard UpperGuard)
open AdjacentSplice (Same)
local notation "M" => RealLinear.mul

def cross (A B : List Value) (x : Value) : Value :=
  add (M (eval x (derivative A)) (eval x B)) (neg (M (eval x A) (eval x (derivative B))))

def square (B : List Value) (x : Value) : Value := M (eval x B) (eval x B)

def margin (m : Value) (D : Int) (DP : 0<D) : Value :=
  ⟨m.v,m.d*(D*D),Int.mul_pos m.pos (Int.mul_pos DP DP)⟩

theorem scaleLower {u z m : Value} {D : Int} (DP : 0<D) (Z : 0<z.v)
    (Bound : le z (atom (D*D))) (MP : 0<m.v) (H : le m u) :
    le (margin m D DP) (M u (inv z)) := by
  rw [ReciprocalOrder0330.invPos Z]
  change m.v*(u.d*z.v) ≤ (u.v*z.d)*(m.d*(D*D))
  change z.v*1 ≤ (D*D)*z.d at Bound
  rw [Int.mul_one] at Bound
  have Q := Int.mul_le_mul_of_nonneg_left Bound (Int.le_of_lt (Int.mul_pos MP u.pos))
  have R := Int.mul_le_mul_of_nonneg_right H
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos DP DP) z.pos))
  simpa only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using Int.le_trans Q R

private theorem reflectNeg {u v : Value} (H : le (neg u) (neg v)) : le v u := by
  change (-u.v)*v.d ≤ (-v.v)*u.d at H
  rw [Int.neg_mul,Int.neg_mul] at H
  exact Int.le_of_neg_le_neg H

theorem scaleUpper {u z m : Value} {D : Int} (DP : 0<D) (Z : 0<z.v)
    (Bound : le z (atom (D*D))) (MP : m.v<0) (H : le u m) :
    le (M u (inv z)) (margin m D DP) := by
  have G : le (neg m) (neg u) := by
    change (-m.v)*u.d ≤ (-u.v)*m.d
    rw [Int.neg_mul,Int.neg_mul]
    exact Int.neg_le_neg H
  have N : 0<(neg m).v := by change 0< -m.v; omega
  have X := scaleLower DP Z Bound N G
  apply reflectNeg
  change (-m.v)*((M u (inv z)).d) ≤ (-(M u (inv z)).v)*(m.d*(D*D))
  change (-m.v)*(u.d*(inv z).d) ≤ ((-u.v)*(inv z).v)*(m.d*(D*D)) at X
  simpa only [RealLinear.mul,Int.neg_mul] using X

theorem squarePos (B : List Value) {a b x : Value} (G : RationalCoordinate0330.Guard B a b)
    (X : InWindow x a b) : 0<(square B x).v := by
  obtain ⟨n,N,H⟩ := G
  have E := TernarySecantGuard0215.nonzero (H x X)
  have V : (eval x B).v<0 ∨ 0<(eval x B).v := by omega
  rcases V with V|V
  · exact Int.mul_pos_of_neg_of_neg V V
  · exact Int.mul_pos V V

theorem lower (A B : List Value) {a b m : Value} {D : Int} (DP : 0<D)
    (G : RationalCoordinate0330.Guard B a b) (MP : 0<m.v)
    (U : ∀ x, InWindow x a b → Bounded D (eval x B))
    (H : ∀ x, InWindow x a b → le m (cross A B x)) :
    ∀ x, InWindow x a b → le (margin m D DP) (jacobian A B x) :=
  fun x X => scaleLower DP (squarePos B G X)
    (bounded_mul (Int.le_of_lt DP) (Int.le_of_lt DP) (U x X) (U x X)).2 MP (H x X)

theorem upper (A B : List Value) {a b m : Value} {D : Int} (DP : 0<D)
    (G : RationalCoordinate0330.Guard B a b) (MP : m.v<0)
    (U : ∀ x, InWindow x a b → Bounded D (eval x B))
    (H : ∀ x, InWindow x a b → le (cross A B x) m) :
    ∀ x, InWindow x a b → le (jacobian A B x) (margin m D DP) :=
  fun x X => scaleUpper DP (squarePos B G X)
    (bounded_mul (Int.le_of_lt DP) (Int.le_of_lt DP) (U x X) (U x X)).2 MP (H x X)

theorem lowerGuard (A B : List Value) {a b m : Value}
    (G : RationalCoordinate0330.Guard B a b) (MP : 0<m.v)
    (H : ∀ x, InWindow x a b → le m (cross A B x)) : LowerGuard (slope A B) a b := by
  obtain ⟨D,DP,U⟩ := (FiniteQuotientModulus.horner B (a:=a) (b:=b)).bound
  exact RationalCoordinateDerivativeGuard0330.lowerGuard A B G
    (m:=margin m D DP) MP (lower A B DP G MP (fun x X => U x x X X) H)

theorem upperGuard (A B : List Value) {a b m : Value}
    (G : RationalCoordinate0330.Guard B a b) (MP : m.v<0)
    (H : ∀ x, InWindow x a b → le (cross A B x) m) : UpperGuard (slope A B) a b := by
  obtain ⟨D,DP,U⟩ := (FiniteQuotientModulus.horner B (a:=a) (b:=b)).bound
  exact RationalCoordinateDerivativeGuard0330.upperGuard A B G
    (m:=margin m D DP) MP (upper A B DP G MP (fun x X => U x x X X) H)

#print axioms scaleLower
#print axioms scaleUpper
#print axioms lowerGuard
#print axioms upperGuard
end CoefficientPole.RationalCrossNumerator0335
