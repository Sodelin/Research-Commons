import ContourImaginary
set_option autoImplicit false
namespace ArcCubicGain
open QuarterArcBridge (den)
open ContourImaginary (half)

def cube (x : Int) := x*x*x

def gain (d a b c : Int) :=
  half d a b*den d c+half d b c*den d a-half d a c*den d b

theorem exact_gain (d a b c : Int) :
    gain d a b c=4*cube d*(b-a)*(c-b)*(c-a) := by
  unfold gain cube den
  rw [ContourImaginary.half_exact,ContourImaginary.half_exact,ContourImaginary.half_exact]
  simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  simp only [show ∀ x : Int, x*4=x+x+x+x by intro x; omega,Int.mul_add,Int.add_mul]
  omega

theorem cube_split (a b c : Int) :
    cube (c-a)-cube (b-a)-cube (c-b)=3*((b-a)*(c-b)*(c-a)) := by
  unfold cube
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  simp only [show ∀ x : Int, x*3=x+x+x by intro x; omega,Int.mul_add,Int.add_mul]
  omega

theorem nonneg_sq (t : Int) : 0≤t*t := by
  if h : 0≤t then exact Int.mul_nonneg h h
  else
    have e : t≤0 := by omega
    exact Int.mul_nonneg_of_nonpos_of_nonpos e e

-- This states the normalized cubic debit with both denominators
-- cleared. The den-product form permits unrelated growth of the slots.
theorem cubic_debit (d a b c : Int) (hd : 0<d) (ab : a≤b) (bc : b≤c) :
    0≤gain d a b c ∧
    (3*cube d)*gain d a b c≤
      4*(cube (c-a)-cube (b-a)-cube (c-b))*(den d a*den d b*den d c) := by
  let DD := d*d
  let mass := (b-a)*(c-b)*(c-a)
  have dd : 0≤DD := nonneg_sq d
  have m : 0≤mass :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have d₃ : 0≤cube d := Int.mul_nonneg dd (by omega)
  have leD (t : Int) : DD≤den d t := by
    unfold den DD
    have h := nonneg_sq t
    omega
  have abD : DD*DD≤den d a*den d b :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right (leD a) dd)
      (Int.mul_le_mul_of_nonneg_left (leD b) (Int.le_trans dd (leD a)))
  have abcD : DD*DD*DD≤den d a*den d b*den d c :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right abD dd)
      (Int.mul_le_mul_of_nonneg_left (leD c)
        (Int.mul_nonneg (Int.le_trans dd (leD a)) (Int.le_trans dd (leD b))))
  have c6 : cube d*cube d=DD*DD*DD := by
    unfold cube DD
    simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have z := Int.mul_le_mul_of_nonneg_left abcD
    (Int.mul_nonneg (by decide : (0:Int)≤4*3) m)
  rw [←c6] at z
  have e : gain d a b c=4*cube d*mass := by
    rw [exact_gain]
    unfold mass
    simp only [Int.mul_assoc]
  rw [e,cube_split]
  change 0≤4*cube d*mass ∧
     (3*cube d)*(4*cube d*mass)≤4*(3*mass)*(den d a*den d b*den d c)
  refine ⟨Int.mul_nonneg (Int.mul_nonneg (by decide) d₃) m,?_⟩
  simpa only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] using z

#print axioms exact_gain
#print axioms cubic_debit
end ArcCubicGain
