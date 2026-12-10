import Lean

namespace AngleBounds

def absZ (a : Int) : Int := max a (-a)

-- A signed integer between the two endpoints has no larger absolute value
-- than their maximum. Multiplication by a positive scale is handled outside.
theorem upper {a b z : Int} (ha : a ≤ z) (hb : z ≤ b) :
    absZ z ≤ max (absZ a) (absZ b) := by
  unfold absZ
  omega

-- On an interval of one sign the nearest endpoint bounds magnitude below.
theorem lower_same_sign {a b z : Int} (ha : a ≤ z) (hb : z ≤ b)
    (hs : 0 ≤ a ∨ b ≤ 0) :
    min (absZ a) (absZ b) ≤ absZ z := by
  unfold absZ
  omega

theorem lower_any {a b z : Int} (ha : a ≤ z) (hb : z ≤ b) :
    (if a ≤ 0 ∧ 0 ≤ b then 0 else min (absZ a) (absZ b)) ≤ absZ z := by
  split
  · unfold absZ
    omega
  · apply lower_same_sign ha hb
    omega

#print axioms upper
#print axioms lower_same_sign
#print axioms lower_any
end AngleBounds
