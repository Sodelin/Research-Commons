import EllipseChord
set_option autoImplicit false
namespace EllipseChord

def weight (a b d t e u : Int) :=
  sq a*sq (skew d t e u)+sq b*sq (along d t e u)

theorem sq_nonneg (x : Int) : 0≤sq x := by
  unfold sq
  by_cases h : 0≤x
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem weight_compare (a b d t e u : Int) (h : sq b≤sq a) :
    sq b*(Z d t*Z e u) ≤ weight a b d t e u ∧
    weight a b d t e u ≤ sq a*(Z d t*Z e u) := by
  rw [←split]
  unfold weight
  simp only [Int.mul_add]
  have l := Int.mul_le_mul_of_nonneg_right h (sq_nonneg (skew d t e u))
  have r := Int.mul_le_mul_of_nonneg_right h (sq_nonneg (along d t e u))
  exact ⟨by omega,by omega⟩

theorem weight_pos (a b d t e u : Int) (ha : 0<sq b) (h : sq b≤sq a)
    (hd : 0<Z d t) (he : 0<Z e u) : 0<weight a b d t e u :=
  Int.lt_of_lt_of_le (Int.mul_pos ha (Int.mul_pos hd he)) (weight_compare a b d t e u h).1

-- Positive lower endpoint permits linear stability in the squared readings:
-- no completed square root is used, and v and u may be merely receipts.
theorem sqrt_stable (u v c E : Int) (hc : 0<c) (hu : c≤u) (hv : c≤v)
    (h₁ : -(E)≤sq u-sq v) (h₂ : sq u-sq v≤E) :
    -(2*c)*(u-v)≤E ∧ (2*c)*(u-v)≤E := by
  have fac : sq u-sq v=(u+v)*(u-v) := by
    rw [Int.mul_comm (u+v) (u-v)]
    simp only [sq,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm]
    omega
  have low : 2*c≤u+v := by omega
  have l : 2*c*(u-v)≤E := by
    by_cases h : 0≤u-v
    · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right low h) (by omega)
    · exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) (by omega)
  have r : 2*c*(v-u)≤E := by
    by_cases h : 0≤v-u
    · have e := Int.mul_le_mul_of_nonneg_right low h
      have z : (u+v)*(v-u) = -((u+v)*(u-v)) := by
        rw [show v-u= -(u-v) by omega,Int.mul_neg]
      rw [z] at e
      omega
    · exact Int.le_trans (Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)) (by omega)
  rw [show -(2*c)*(u-v)=2*c*(v-u) by
    rw [Int.neg_mul,←Int.mul_neg,show -(u-v)=v-u by omega]]
  exact ⟨r,l⟩

-- A uniform estimate even when the smaller axis goes to zero: use
-- a squared difference instead of dividing by a positive lower bound.
theorem sqrt_uniform (u v E : Int) (hu : 0≤u) (hv : 0≤v)
    (h₁ : -E≤sq u-sq v) (h₂ : sq u-sq v≤E) : sq (u-v)≤E := by
  by_cases h : v≤u
  · have t := Int.mul_nonneg (show 0≤u-v by omega) (show 0≤2*v by omega)
    have eq : sq (u-v)+(u-v)*(2*v)=sq u-sq v := by
      simp only [show (2:Int)=1+1 by rfl,sq,Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_add,
        Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      omega
    omega
  · have t := Int.mul_nonneg (show 0≤v-u by omega) (show 0≤2*u by omega)
    have eq : sq (u-v)+(v-u)*(2*u)=sq v-sq u := by
      simp only [show (2:Int)=1+1 by rfl,sq,Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_add,
        Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
      omega
    omega

#print axioms sqrt_uniform
#print axioms weight_compare
#print axioms weight_pos
#print axioms sqrt_stable
end EllipseChord
