import Std
set_option autoImplicit false
namespace SuccessorMultiplication

def localAdd (x y z : Nat) : Prop :=
  Nat.succ (z*x)*Nat.succ (z*y)=Nat.succ ((z*z)*Nat.succ (x*y))

theorem left_expand (x y z : Nat) :
    (z*x+1)*(z*y+1) = (z*z)*(x*y)+z*(x+y)+1 := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  ac_rfl

theorem right_expand (x y z : Nat) :
    (z*z)*(x*y+1)+1 = (z*z)*(x*y)+z*z+1 := by
  rw [Nat.mul_add, Nat.mul_one]

theorem add_at_nonzero (x y z : Nat) (hz : 0<z) :
    localAdd x y z ↔ x+y=z := by
  change (z*x+1)*(z*y+1)=(z*z)*(x*y+1)+1 ↔ x+y=z
  rw [left_expand,right_expand]
  constructor
  · intro h
    exact Nat.eq_of_mul_eq_mul_left hz (Nat.add_left_cancel (Nat.add_right_cancel h))
  · intro h
    rw [h]

def addGraph (x y z : Nat) : Prop :=
  (z=0 ∧ localAdd x (Nat.succ y) 1) ∨ (z≠0 ∧ localAdd x y z)

theorem add_recovered (x y z : Nat) : addGraph x y z ↔ x+y=z := by
  by_cases h : z=0
  · subst z
    have h1 := add_at_nonzero x (Nat.succ y) 1 (by decide)
    constructor
    · rintro (⟨_,ha⟩ | ⟨hn,_⟩)
      · have he := h1.mp ha
        omega
      · exact False.elim (hn rfl)
    · intro ha
      exact Or.inl ⟨rfl,h1.mpr (by omega)⟩
  · have h1 := add_at_nonzero x y z (Nat.pos_of_ne_zero h)
    constructor
    · rintro (⟨hz,_⟩ | ⟨_,ha⟩)
      · exact False.elim (h hz)
      · exact h1.mp ha
    · intro ha
      exact Or.inr ⟨h,h1.mpr ha⟩

#print axioms add_at_nonzero
#print axioms add_recovered
end SuccessorMultiplication
