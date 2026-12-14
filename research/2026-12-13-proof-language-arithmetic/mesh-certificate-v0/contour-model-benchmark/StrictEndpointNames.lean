import StrictContours
set_option autoImplicit false
namespace StrictContours

theorem ordered (a : Band) : a.L≤a.U :=
  Int.le_of_mul_le_mul_left (cross a a) a.pos

def Lower (p q : Int) := ∃ b : Band, p*b.D<q*b.L
def Upper (p q : Int) := ∃ b : Band, q*b.U<p*b.D

theorem lower_exact (p q : Int) (hq : 0<q) : Scalar p q ↔ Lower p q := by
  constructor
  · rintro ⟨b,h,_⟩
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨b,h,Int.lt_of_lt_of_le h (Int.mul_le_mul_of_nonneg_left (ordered b) (Int.le_of_lt hq))⟩

theorem upper_exact (p q : Int) (hq : 0<q) : Scalar (-p) (-q) ↔ Upper p q := by
  constructor
  · rintro ⟨b,_,u⟩
    rw [Int.neg_mul,Int.neg_mul] at u
    exact ⟨b,by omega⟩
  · rintro ⟨b,h⟩
    have l := Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (ordered b) (Int.le_of_lt hq)) h
    refine ⟨b,?_,?_⟩ <;> rw [Int.neg_mul,Int.neg_mul] <;> omega

theorem endpoint_names (p q : Int) (hq : 0<q) :
    (Probe Arc p q ↔ Lower p q) ∧ (Probe Square p q ↔ Lower p q) ∧
    (Probe Arc (-p) (-q) ↔ Upper p q) ∧ (Probe Square (-p) (-q) ↔ Upper p q) :=
  ⟨(equivalence p q).1.trans (lower_exact p q hq), (equivalence p q).2.trans (lower_exact p q hq),
    (equivalence (-p) (-q)).1.trans (upper_exact p q hq),
    (equivalence (-p) (-q)).2.trans (upper_exact p q hq)⟩

-- Every rational gap is detected. No density or external supply axiom.
theorem located (p q r s : Int) (hq : 0<q) (hs : 0<s) (gap : p*s<r*q) :
    Lower p q ∨ Upper r s := by
  let N := q*s+1
  have hn : 0<N := by have := Int.mul_pos hq hs; unfold N; omega
  obtain ⟨g,fine⟩ := fine_grid N hn
  obtain ⟨R,V,v⟩ := (supplies g).1
  obtain ⟨_,b,_,_,w⟩ := arc_covers g R V v
  if l : p*b.D<q*b.L then exact Or.inl ⟨b,l⟩
  else
    refine Or.inr ⟨b,?_⟩
    apply Int.lt_of_not_ge
    intro u
    have h := Int.mul_le_mul_of_nonneg_left (Int.le_of_not_gt l) (Int.le_of_lt hs)
    have k := Int.mul_le_mul_of_nonneg_left u (Int.le_of_lt hq)
    have j := Int.mul_le_mul_of_nonneg_right (Int.add_one_le_of_lt gap) (Int.le_of_lt b.pos)
    have z := w N hn fine
    have o := ordered b
    have bp := b.pos
    unfold N at z
    simp only [Int.add_mul,Int.one_mul,Int.mul_sub,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at h k j z
    have zz := Int.mul_le_mul_of_nonneg_left (show b.U≤b.L by omega) (Int.le_of_lt (Int.mul_pos hq hs))
    simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at zz
    omega

#print axioms endpoint_names
#print axioms located
end StrictContours
