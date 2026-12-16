import LaurentTwoMargin0125
import NamedBivariateGuard0030
set_option autoImplicit false
namespace CoefficientPole.JointResidualCorrection0135
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariateGuard0030 (quotient)
open SymbolicResidual0015 (disp residual)
open RationalShiftFactor0000 (power)
open AdjacentSplice (Same same_trans)
open CubicTiltFTC (prod)
open GaugeReplay (carryAdd)
open EndpointMotion (add)
open OrientedCut (neg)
open RationalProgram (inv)
local notation "M" => RealLinear.mul

def stock (q : Row) (l : Nat) (x y : Value) : Value :=
  M (power (disp x y) l) (read q y)

def source (p q : Row) (l k : Nat) (x y : Value) : Value :=
  M (M (power (disp x y) k) (read p y)) (inv (stock q l x y))

def both (p q : Row) (l k : Nat) (x y : Value) : Value :=
  quotient (suffix p l) (suffix q k) x y

def crossStock (q : Row) (l k : Nat) (x y : Value) : Value :=
  M (stock q l x y) (suffix q k x y)

def correction (p q : Row) (l k : Nat) (x y : Value) : Value :=
  add (M (M (power (disp x y) l) (suffix p l x y)) (residual q k x y))
    (neg (M (M (power (disp x y) k) (suffix q k x y)) (residual p l x y)))

private theorem swap (a b c : Value) : Same (M (M a b) c) (M (M a c) b) := by
  simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem cancelLeft (d b a : Value) (D : d.v≠0) :
    Same (M (M d b) (M a (inv d))) (M a b) := by
  refine same_trans ?_ (CancelledHoleAudit2325.cancel_mul_inv d (M a b) D)
  simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem cancelRight (d b a : Value) (D : b.v≠0) :
    Same (M (M d b) (M a (inv b))) (M d a) := by
  refine same_trans ?_ (CancelledHoleAudit2325.cancel_mul_inv b (M d a) D)
  simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem crossAlg (l k p q a b : Value) :
    Same (add (M (M k (add p (M l a))) b)
      (add (M (M l a) q) (neg (M (M k b) p))))
      (M (M l (add q (M k b))) a) := by
  simp only [Same,RealLinear.mul,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,
    Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

theorem cross (p q : Row) (l k : Nat) (x y : Value)
    (D : (stock q l x y).v≠0) (S : (suffix q k x y).v≠0) :
    Same (add (M (crossStock q l k x y) (source p q l k x y)) (correction p q l k x y))
      (M (crossStock q l k x y) (both p q l k x y)) := by
  unfold both source crossStock quotient
  exact same_trans (carryAdd (cancelLeft _ _ _ D) rfl)
    (same_trans (carryAdd (prod (prod rfl (SymbolicResidual0015.decompose p l x y)) rfl) rfl)
      (same_trans (crossAlg ..)
        (same_trans (prod (prod rfl (SymbolicResidual0015.decompose q k x y).symm) rfl)
          (cancelRight _ _ _ S).symm)))

private theorem distrib (u v w : Value) : Same (M u (add v w)) (add (M u v) (M u w)) := by
  simp only [Same,add,AdjacentSplice.plus,RealLinear.mul,Int.mul_add,Int.add_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

private theorem peel {a u v : Value} (AZ : a.v≠0) (H : Same (M a u) (M a v)) : Same u v := by
  change (a.v*u.v)*(a.d*v.d)=(a.v*v.v)*(a.d*u.d) at H
  change u.v*v.d=v.v*u.d
  apply Int.eq_of_mul_eq_mul_right (Int.mul_ne_zero AZ (Int.ne_of_gt a.pos))
  calc
    (u.v*v.d)*(a.v*a.d) = (a.v*u.v)*(a.d*v.d) := by ac_rfl
    _ = (a.v*v.v)*(a.d*u.d) := H
    _ = (v.v*u.d)*(a.v*a.d) := by ac_rfl

/-- The signed correction is explicit, with neither Taylor residual assumed
    to vanish at a rational approximation to the root. -/
theorem corrected (p q : Row) (l k : Nat) (x y : Value)
    (D : (stock q l x y).v≠0) (S : (suffix q k x y).v≠0) :
    Same (add (source p q l k x y) (M (correction p q l k x y) (inv (crossStock q l k x y))))
      (both p q l k x y) := by
  let d := crossStock q l k x y
  have E : d.v≠0 := Int.mul_ne_zero D S
  apply peel E
  refine same_trans (distrib ..) (same_trans (carryAdd rfl ?_) (cross p q l k x y D S))
  change Same (M d (M (correction p q l k x y) (inv d))) (correction p q l k x y)
  refine same_trans ?_ (CancelledHoleAudit2325.cancel_mul_inv d _ E)
  simp only [Same,RealLinear.mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

#print axioms cross
#print axioms corrected
open FiniteIntervalBounds (Bounded bounded_mul)
open RationalProgram (Away)

private theorem nv {x : Value} {n : Int} (H : Away n x) : x.v≠0 := by
  intro Z
  have P := x.pos
  rcases H with H|H <;> simp only [Z,Int.neg_zero,Int.mul_zero] at H <;> omega

private theorem subtract (x y : Value) : Same (add (add x y) (neg x)) y := by
  simp only [Same,add,neg,AdjacentSplice.plus,Int.mul_add,Int.add_mul,
    Int.neg_mul,Int.mul_neg,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

def error (p q : Row) (l k : Nat) (x y : Value) : Value :=
  M (correction p q l k x y) (inv (crossStock q l k x y))

/-- If correction is bounded by L and cross stock is at least 1/r in
    magnitude, the exact discrepancy has magnitude at most L*r. -/
theorem errorBound (p q : Row) (l k : Nat) (x y : Value) {r L : Int}
    (D : (stock q l x y).v≠0) (S : (suffix q k x y).v≠0)
    (R : 0<r) (P : 0≤L) (G : Away r (crossStock q l k x y))
    (A : Bounded L (correction p q l k x y)) :
    Same (add (both p q l k x y) (neg (source p q l k x y))) (error p q l k x y) ∧
      Bounded (L*r) (error p q l k x y) := by
  refine ⟨same_trans (carryAdd (corrected p q l k x y D S).symm rfl) (subtract _ _),?_⟩
  exact bounded_mul P (Int.le_of_lt R) A (RationalProgram.inv_box R G)

#print axioms errorBound
end CoefficientPole.JointResidualCorrection0135
