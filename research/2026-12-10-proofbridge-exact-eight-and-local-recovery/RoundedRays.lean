import Std
namespace RoundedRays
def half (m : Int) := 7*m/2
def third (m : Int) := (17*m-3)/3
def quarter (m : Int) := (25*m-2)/4

theorem half_step (m : Int) : half (m+2) = half m+7 := by unfold half; omega
theorem third_step (m : Int) : third (m+3) = third m+17 := by unfold third; omega
theorem quarter_step (m : Int) : quarter (m+4) = quarter m+25 := by unfold quarter; omega

theorem half_affine (m : Int) : 0≤2*half m-(7*m-1) ∧ 2*half m-(7*m-1)<2 := by
  unfold half; omega
theorem third_affine (m : Int) : 0≤3*third m-(17*m-5) ∧ 3*third m-(17*m-5)<3 := by
  unfold third; omega
theorem quarter_affine (m : Int) : 0≤4*quarter m-(25*m-5) ∧ 4*quarter m-(25*m-5)<4 := by
  unfold quarter; omega

#print axioms half_step
#print axioms third_step
#print axioms quarter_step
#print axioms half_affine
#print axioms third_affine
#print axioms quarter_affine
end RoundedRays
