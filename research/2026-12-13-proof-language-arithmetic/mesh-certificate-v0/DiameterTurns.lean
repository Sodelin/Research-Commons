import HalfTurn
set_option autoImplicit false
namespace Diamond

-- Read the FULL circumference in a unit twice as long. Neither phase nor
-- winding is changed. This changes just the positive length stock.
def DiameterFamily (D : Int) : QuadraticNames.Family :=
  fun n x S => ∃ R, FullFamily D n x R ∧ S=2*R

-- At every resolution, the full circumference in diameters and the half
-- circumference in radii are identical after changing stock. No power or
-- metric square is needed in this conversion.
theorem diameter_records (D : Int) (n : Nat) (x S : Int) :
    DiameterFamily D n x S ↔ ∃ y R, HalfFamily D n y R ∧ x=2*y ∧ S=2*R := by
  constructor
  · rintro ⟨R,h,rfl⟩
    rw [exact_family] at h
    obtain ⟨y,h,e⟩ := h
    exact ⟨y,R,h,e,rfl⟩
  · rintro ⟨y,R,h,rfl,rfl⟩
    refine ⟨R,?_,rfl⟩
    rw [exact_family]
    exact ⟨y,h,rfl⟩

theorem diameter_names (D a b : Int) :
    (QuadraticNames.lower (DiameterFamily D) a b ↔ QuadraticNames.lower (HalfFamily D) a b) ∧
    (QuadraticNames.upper (DiameterFamily D) a b ↔ QuadraticNames.upper (HalfFamily D) a b) := by
  have low_forward {m x r : Int} (h : 2*r≤m*(b*(2*x)-a*(2*r))) :
      r≤m*(b*x-a*r) := by
    have e : m*(b*(2*x)-a*(2*r))=2*(m*(b*x-a*r)) := by
      simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    rw [e] at h
    omega
  have low_back {m x r : Int} (h : r≤m*(b*x-a*r)) :
      2*r≤m*(b*(2*x)-a*(2*r)) := by
    have e : m*(b*(2*x)-a*(2*r))=2*(m*(b*x-a*r)) := by
      simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    rw [e]; omega
  have up_forward {m x r : Int} (h : 2*r≤m*(a*(2*r)-b*(2*x))) :
      r≤m*(a*r-b*x) := by
    have e : m*(a*(2*r)-b*(2*x))=2*(m*(a*r-b*x)) := by
      simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    rw [e] at h
    omega
  have up_back {m x r : Int} (h : r≤m*(a*r-b*x)) :
      2*r≤m*(a*(2*r)-b*(2*x)) := by
    have e : m*(a*(2*r)-b*(2*x))=2*(m*(a*r-b*x)) := by
      simp only [Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
    rw [e]; omega
  constructor
  · constructor
    · rintro ⟨k,m,hm,h⟩
      refine ⟨k,m,hm,fun n x R hn hx => ?_⟩
      exact low_forward (h n (2*x) (2*R) hn ((diameter_records _ _ _ _).2 ⟨x,R,hx,rfl,rfl⟩))
    · rintro ⟨k,m,hm,h⟩
      refine ⟨k,m,hm,fun n x S hn hx => ?_⟩
      obtain ⟨y,R,hY,rfl,rfl⟩ := (diameter_records _ _ _ _).1 hx
      exact low_back (h n y R hn hY)
  · constructor
    · rintro ⟨k,m,hm,h⟩
      refine ⟨k,m,hm,fun n x R hn hx => ?_⟩
      exact up_forward (h n (2*x) (2*R) hn ((diameter_records _ _ _ _).2 ⟨x,R,hx,rfl,rfl⟩))
    · rintro ⟨k,m,hm,h⟩
      refine ⟨k,m,hm,fun n x S hn hx => ?_⟩
      obtain ⟨y,R,hY,rfl,rfl⟩ := (diameter_records _ _ _ _).1 hx
      exact up_back (h n y R hn hY)

#print axioms diameter_records
#print axioms diameter_names
end Diamond
