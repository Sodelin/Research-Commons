import CutAddition
set_option autoImplicit false
namespace RelationalTail
open ModulusZone
variable {F G H : Family}

theorem supply_iff_sum :
    Supply (sumName F G) ↔ Supply F ∧ Supply G := by
  constructor
  · intro h
    have both (n : Nat) : (∃ x, Late F n x) ∧ (∃ y, Late G n y) := by
      obtain ⟨z,hz⟩ := h n
      obtain ⟨x,y,hx,hy,_⟩ := sum_late.mp hz
      exact ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨fun n => (both n).1,fun n => (both n).2⟩
  · exact fun h => sum_supply h.1 h.2

-- Independent pairing prevents spurious cancellation of unresolved tails.
theorem cauchy_iff_sum (s : Supply F) (t : Supply G) :
    Cauchy (sumName F G) ↔ Cauchy F ∧ Cauchy G := by
  constructor
  · intro h
    constructor
    · intro k hk
      obtain ⟨n,hn⟩ := h k hk
      obtain ⟨z,hz⟩ := t n
      refine ⟨n,?_⟩
      intro x y a b e
      exact hn _ _ (sum_late.mpr ⟨x,z,a,hz,rfl⟩) (sum_late.mpr ⟨y,z,b,hz,rfl⟩)
        ((sep_translate _ _ z k).mpr e)
    · intro k hk
      obtain ⟨n,hn⟩ := h k hk
      obtain ⟨z,hz⟩ := s n
      refine ⟨n,?_⟩
      intro x y a b e
      apply hn _ _ (sum_late.mpr ⟨z,x,hz,a,rfl⟩) (sum_late.mpr ⟨z,y,hz,b,rfl⟩)
      rw [plus_symm z x,plus_symm z y]
      exact (sep_translate _ _ z k).mpr e
  · exact fun h => sum_cauchy h.1 h.2

theorem order_cancel (s : Supply H) (c : Cauchy H) :
    Below (sumName F H) (sumName G H) ↔ Below F G := by
  constructor
  · intro h k hk
    obtain ⟨n,hn⟩ := h k hk
    obtain ⟨z,hz⟩ := s n
    refine ⟨n,?_⟩
    intro x y a b e
    exact hn _ _ (sum_late.mpr ⟨x,z,a,hz,rfl⟩) (sum_late.mpr ⟨y,z,b,hz,rfl⟩)
      ((sep_translate _ _ z k).mpr e)
  · intro h k hk
    have p := Int.mul_pos (show (0:Int)<2 by decide) hk
    obtain ⟨m,u⟩ := h (2*k) p
    obtain ⟨n,v⟩ := c (2*k) p
    refine ⟨max m n,?_⟩
    intro z w a b bad
    obtain ⟨x,y,hx,hy,rfl⟩ := sum_late.mp a
    obtain ⟨i,j,hi,hj,rfl⟩ := sum_late.mp b
    rcases split bad (plus x j) with g|g
    · exact u x i (lower_cutoff (Nat.le_max_left _ _) hx) (lower_cutoff (Nat.le_max_left _ _) hi)
        ((sep_translate _ _ _ _).mp g)
    · rw [plus_symm x j,plus_symm x y] at g
      exact v y j (lower_cutoff (Nat.le_max_right _ _) hy) (lower_cutoff (Nat.le_max_right _ _) hj)
        ((sep_translate _ _ _ _).mp g)

#print axioms supply_iff_sum
#print axioms cauchy_iff_sum
#print axioms order_cancel
end RelationalTail
