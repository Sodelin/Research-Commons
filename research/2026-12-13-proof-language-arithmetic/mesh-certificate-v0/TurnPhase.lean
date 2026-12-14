import Init
import Init.Omega
set_option autoImplicit false
namespace TurnPhase

-- A turn grid has m ticks per turn. The state is a residue and a
-- separate signed winding; neither field is a timestamp.
def phase (m x : Int) := x % m
def winding (m x : Int) := x / m

theorem recovered (m x : Int) :
    phase m x + m*winding m x=x := Int.emod_add_ediv x m
theorem phase_range (m x : Int) (hm : 0<m) :
    0≤phase m x ∧ phase m x<m :=
  ⟨Int.emod_nonneg x (Int.ne_of_gt hm),Int.emod_lt_of_pos x hm⟩

theorem phase_join (m x y : Int) :
    phase m (x+y)=phase m (phase m x+phase m y) := Int.add_emod x y m

-- Residue composition is static; the carry goes into the winding field.
theorem winding_join (m x y : Int) (hm : 0<m) :
    winding m (x+y)=winding m x+winding m y+winding m (phase m x+phase m y) := by
  have L := recovered m (x+y)
  have X := recovered m x
  have Y := recovered m y
  have C := recovered m (phase m x+phase m y)
  rw [phase_join] at L
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hm)
  simp only [Int.mul_add]
  omega

-- No pure orientation readout can determine an unwrapped turn count.
theorem phase_forgets (m x k : Int) : phase m (x+m*k)=phase m x := by
  rw [phase_join]
  unfold phase
  rw [Int.mul_emod,Int.emod_self,Int.zero_mul,Int.zero_emod,Int.add_zero,Int.emod_emod]

theorem separate_example (m : Int) (hm : 0<m) :
    phase m 0=phase m m ∧ winding m 0≠winding m m := by
  change 0%m=m%m ∧ 0/m≠m/m
  have h := Int.ne_of_gt hm
  rw [Int.zero_emod,Int.emod_self,Int.zero_ediv,Int.ediv_self h]
  exact ⟨rfl,by decide⟩

#print axioms winding_join
#print axioms separate_example
end TurnPhase
