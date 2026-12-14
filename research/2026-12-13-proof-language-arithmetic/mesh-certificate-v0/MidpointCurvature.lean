import SquareFold
set_option autoImplicit false
namespace MidpointCurvature
open QuarterArcBridge

-- Cleared second difference of the reciprocal endpoint speed.
theorem clearance (d t h : Int) :
    (den d (t-h)+den d (t+h))*den d t-2*(den d (t-h)*den d (t+h)) =
    2*(h*h)*(3*(t*t)-d*d-h*h) := by
  have two (z : Int) : z*2=z+z := by rw [show (2:Int)=1+1 by rfl, Int.mul_add, Int.mul_one]
  unfold den
  simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,
      Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  rw [show (2:Int)*3=2+2+2 by rfl]
  simp only [Int.mul_add, two]
  omega

-- This criterion holds for all positive half-widths, not just
-- the two regression cells. For a positive chart scale no denominator
-- changes the sign after clearance.
theorem sign_test (d t h : Int) (hh : 0<h) :
    let D := (den d (t-h)+den d (t+h))*den d t-2*(den d (t-h)*den d (t+h))
    let C := 3*(t*t)-d*d-h*h
    (0≤D ↔ 0≤C) ∧ (D≤0 ↔ C≤0) := by
  dsimp only
  rw [clearance]
  have hp : 0<2*(h*h) := Int.mul_pos (by decide) (Int.mul_pos hh hh)
  have h0 : (2*(h*h))*0=0 := Int.mul_zero _
  constructor
  · constructor
    · intro H
      rw [←h0] at H
      exact Int.le_of_mul_le_mul_left H hp
    · exact Int.mul_nonneg (Int.le_of_lt hp)
  · constructor
    · intro H
      rw [←h0] at H
      exact Int.le_of_mul_le_mul_left H hp
    · exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hp)

-- Even at identical widths, there is no generic one-sided midpoint
-- comparison against the trapezoidal endpoint average over the quarter.
theorem opposite_signs :
    (den 4 0+den 4 2)*den 4 1-2*(den 4 0*den 4 2)<0 ∧
    0<(den 4 2+den 4 4)*den 4 3-2*(den 4 2*den 4 4) := by decide

-- A regression check on the actual square samples, not on mock
-- interval data: both sides use midpoint tags but their meshes differ.
theorem mismatch_fixture :
    let p := SquarePeriod.atEdge (4,0) (4,4)
    let q := SquarePeriod.atEdge (4,-4) (4,-2)
    let r := SquarePeriod.atEdge (4,-2) (4,0)
    let D := p.2*q.2*r.2
    let X := p.1.1*q.2*r.2+q.1.1*r.2*p.2+r.1.1*p.2*q.2
    let Y := p.1.2*q.2*r.2+q.1.2*r.2*p.2+r.1.2*p.2*q.2
    0<D ∧ 425*X=18*D ∧ 425*Y=676*D := by decide

#print axioms clearance
#print axioms opposite_signs
#print axioms sign_test
#print axioms mismatch_fixture
end MidpointCurvature
