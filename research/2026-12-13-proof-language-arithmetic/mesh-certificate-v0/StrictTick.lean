import RelationalTail
import UniformCellPlan
set_option autoImplicit false
namespace RelationalTail
open ModulusZone

variable {F : Family} {S : Int}
def Bracket (F : Family) (S j : Int) (hs : 0<S) :=
  Lower F ⟨j-1,S,hs⟩ ∧ Upper F ⟨j+1,S,hs⟩

theorem nearest (hs : 0<S) (x : Value) :
    Sep (2*S) ⟨tick S x-1,S,hs⟩ x ∧ Sep (2*S) x ⟨tick S x+1,S,hs⟩ := by
  have e := signed_tick S x
  simp only [Int.add_mul,Int.sub_mul,Int.mul_assoc] at e
  have a : x.d ≤ 2*(x.v*S-(tick S x-1)*x.d) := by
    rw [Int.sub_mul,Int.one_mul,Int.mul_comm x.v]
    omega
  have b : x.d ≤ 2*((tick S x+1)*x.d-x.v*S) := by
    rw [Int.add_mul,Int.one_mul,Int.mul_comm x.v]
    omega
  have l := Int.mul_le_mul_of_nonneg_left a (Int.le_of_lt hs)
  have u := Int.mul_le_mul_of_nonneg_left b (Int.le_of_lt hs)
  rw [←Int.mul_assoc, Int.mul_comm S 2] at l u
  rw [Int.mul_comm S x.d] at u
  exact ⟨l,u⟩

-- Any one admitted reading at or after the cutoff works. No extraction
-- of an infinite sequence of witnesses or exact floor of a limit.
theorem every_tick (c : Cauchy F) (hs : 0<S) :
    ∃ n, ∀ x, Late F n x → Bracket F S (tick S x) hs := by
  obtain ⟨n,h⟩ := c (2*(2*S)) (by omega)
  refine ⟨n,?_⟩
  intro x hx
  obtain ⟨l,u⟩ := nearest hs x
  exact ⟨⟨2*(2*S),by omega,n,fun y hy => (split l y).resolve_right (h x y hx hy)⟩,
    ⟨2*(2*S),by omega,n,fun y hy => (split u y).resolve_left (h y x hy hx)⟩⟩

theorem inside {j : Int} {hs : 0<S} (b : Bracket F S j hs) :
    ∃ n, ∀ y, Late F n y → (j-1)*y.d<y.v*S ∧ y.v*S<(j+1)*y.d := by
  obtain ⟨⟨k,t,n,l⟩,⟨i,u,m,r⟩⟩ := b
  exact ⟨max n m,fun y hy =>
    ⟨pos t (l y (lower_cutoff (Nat.le_max_left _ _) hy)),
      pos u (r y (lower_cutoff (Nat.le_max_right _ _) hy))⟩⟩

theorem cauchy_iff_bracket (s : Supply F) :
    Cauchy F ↔ ∀ S (hs : 0<S), ∃ j, Bracket F S j hs := by
  constructor
  · intro c S hs
    obtain ⟨n,h⟩ := every_tick c hs
    obtain ⟨x,hx⟩ := s n
    exact ⟨_,h x hx⟩
  · intro f k hk
    obtain ⟨j,b⟩ := f (2*k) (by omega)
    obtain ⟨n,h⟩ := inside b
    refine ⟨n,?_⟩
    intro x y a d bad
    have l := Int.mul_lt_mul_of_pos_left (h y d).1 x.pos
    have u := Int.mul_lt_mul_of_pos_left (h x a).2 y.pos
    simp only [Sep,show (2:Int)=1+1 by rfl,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,
      Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at l u bad
    omega

theorem cross_tick (s : Supply F) {T j i : Int} {hs : 0<S} {ht : 0<T}
    (a : Bracket F S j hs) (b : Bracket F T i ht) :
    (j-1)*T<(i+1)*S := by
  obtain ⟨n,h⟩ := inside a
  obtain ⟨m,g⟩ := inside b
  obtain ⟨x,z⟩ := s (max n m)
  have l := Int.mul_lt_mul_of_pos_left (h x (lower_cutoff (Nat.le_max_left _ _) z)).1 ht
  have u := Int.mul_lt_mul_of_pos_left (g x (lower_cutoff (Nat.le_max_right _ _) z)).2 hs
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt x.pos)
  simp only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at l u ⊢
  exact Int.lt_trans l u

-- Width two ticks is optimal when endpoints have fixed denominator S
-- and both are required to be strict: even the constant zero name
-- has no strict bracketing pair only one tick apart.
def zeros : Family := fun _ x => x.v=0
theorem sharp (hs : 0<S) :
    Supply zeros ∧ Cauchy zeros ∧
      ¬∃ j : Int, Lower zeros ⟨j,S,hs⟩ ∧ Upper zeros ⟨j+1,S,hs⟩ := by
  let z : Value := ⟨0,1,by decide⟩
  have atz (n : Nat) : Late zeros n z := ⟨n,Nat.le_refl _,rfl⟩
  refine ⟨fun n => ⟨z,atz n⟩,?_,?_⟩
  · intro k _
    refine ⟨0,?_⟩
    rintro x y ⟨_,_,h⟩ ⟨_,_,g⟩ e
    simp only [zeros] at h g
    simp only [Sep,h,g,Int.zero_mul,Int.sub_self,Int.mul_zero] at e
    exact Int.not_le_of_gt (Int.mul_pos y.pos x.pos) e
  · rintro ⟨j,⟨k,u,n,l⟩,⟨m,v,t,r⟩⟩
    have a := pos u (l z (atz n))
    have b := pos v (r z (atz t))
    simp only [z,Int.zero_mul,Int.mul_one] at a b
    omega

#print axioms sharp
#print axioms every_tick
#print axioms cauchy_iff_bracket
#print axioms cross_tick
end RelationalTail
