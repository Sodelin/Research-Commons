import Lean
namespace A7TightLattice

/-- The residue map vanishes on the integer span of the three checked loop vectors. -/
theorem onlyIf (a d t x y z : Int)
    (ha : a = -6*x-y+z) (hd : d = 14*x+y+z) (ht : t = -4*x+2*y-z) :
    (40 : Int) ∣ d-3*a-2*t := by
  refine ⟨x, ?_⟩
  omega

/-- The whole kernel has an integer representation; the coefficients need not be nonnegative. -/
theorem ifDvd (a d t : Int) (hr : (40 : Int) ∣ d-3*a-2*t) :
    ∃ x y z : Int, a = -6*x-y+z ∧ d = 14*x+y+z ∧ t = -4*x+2*y-z := by
  obtain ⟨x, hx⟩ := hr
  refine ⟨x, 10*x+a+t, 16*x+2*a+t, ?_, ?_, ?_⟩ <;> omega

theorem straightRay (m x y z : Int)
    (ha : (0 : Int) = -6*x-y+z)
    (hd : m = 14*x+y+z)
    (ht : (0 : Int) = -4*x+2*y-z) : (40 : Int) ∣ m := by
  exact ⟨x, by omega⟩

#print axioms onlyIf
#print axioms ifDvd
#print axioms straightRay
end A7TightLattice
