import FiniteScalarModulus
set_option autoImplicit false
namespace FiniteScalarModulus
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (Near atom)
open SignedOrderCore PairArithmetic

/-- A positive integer majorant computed from the given rational spelling.
    This need not be the smallest possible majorant. -/
def major (z : Value) : Int :=
  if 0<z.v then z.v else if 0< -z.v then -z.v else 1

theorem major_bounds (z : Value) :
    0<major z ∧ le (atom (-major z)) z ∧ le z (atom (major z)) := by
  have h : 0<major z ∧ -major z≤z.v ∧ z.v≤major z := by
    unfold major
    by_cases n : 0<z.v
    · have e := negOrder (weak n)
      rw [Int.neg_zero] at e
      rw [if_pos n]
      exact ⟨n,tri e (weak n),refl _⟩
    rw [if_neg n]
    by_cases d : 0< -z.v
    · rw [if_pos d]
      exact ⟨d,by rw [Int.neg_neg];exact refl _,tri (order n) (weak d)⟩
    rw [if_neg d]
    have u := negOrder (order d)
    rw [Int.neg_zero,Int.neg_neg] at u
    exact ⟨positive 0,tri (show (-1:Int)≤0 by decide) u,tri (order n) (weak (positive 0))⟩
  obtain ⟨p,s,t⟩ := h
  have e := scale p (show 1≤z.d from z.pos)
  rw [timesComm _ 1,Int.one_mul] at e
  have r := negOrder e
  rw [timesComm (major z) z.d,←timesNeg,timesComm] at r
  refine ⟨p,?_⟩
  dsimp only [le,atom]
  rw [timesComm z.v 1,Int.one_mul]
  exact ⟨tri r s,tri t e⟩

theorem explicit_scalar (c : Value) (j : Int) (hj : 0<j) {x y : Value}
    (h : Near (j*major c) x y) : Near j (RealLinear.mul x c) (RealLinear.mul y c) :=
  RateContinuity.pull hj (RealLinear.slope x y c) (major_bounds c).2 h

#print axioms major_bounds
#print axioms explicit_scalar
end FiniteScalarModulus
