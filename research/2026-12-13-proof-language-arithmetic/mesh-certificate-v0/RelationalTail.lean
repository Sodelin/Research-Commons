import ModulusZone
set_option autoImplicit false
namespace RelationalTail
open ModulusZone
abbrev Family := Nat → Value → Prop

-- R n x need not be functional, nested, or inhabited at every n.
def Late (R : Family) (n : Nat) (x : Value) := ∃ i, n≤i ∧ R i x
def Supply (R : Family) := ∀ n, ∃ x, Late R n x
def Sep (k : Int) (x y : Value) := x.d*y.d ≤ k*(y.v*x.d-x.v*y.d)
def Lower (R : Family) (p : Value) :=
  ∃ k : Int, 0<k ∧ ∃ n, ∀ x, Late R n x → Sep k p x
def Upper (R : Family) (p : Value) :=
  ∃ k : Int, 0<k ∧ ∃ n, ∀ x, Late R n x → Sep k x p
-- F is eventually no larger than G up to every strict tolerance.
def Below (F G : Family) := ∀ k : Int, 0<k → ∃ n, ∀ x y,
  Late F n x → Late G n y → ¬Sep k y x
def Cauchy (F : Family) := Below F F

variable {F G : Family} {n m : Nat} {p q x y : Value} {k : Int}

theorem lower_cutoff (h : n≤m) (s : Late F m x) : Late F n x := by
  obtain ⟨i,t,r⟩ := s
  exact ⟨i,Nat.le_trans h t,r⟩

theorem split (h : Sep k x y) (z : Value) :
    Sep (2*k) x z ∨ Sep (2*k) z y := by
  unfold Sep at *
  by_cases a : x.d*z.d ≤ 2*k*(z.v*x.d-x.v*z.d)
  · exact .inl a
  apply Or.inr
  have i := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt (Int.mul_pos (show (0:Int)<2 by decide) z.pos))
  have j := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge a) y.pos
  apply Int.le_of_mul_le_mul_left _ x.pos
  simp only [show (2:Int)=1+1 by rfl,Int.mul_one,Int.one_mul,Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at i j ⊢
  omega

theorem pos (hk : 0<k) (h : Sep k x y) : x.v*y.d<y.v*x.d := by
  have a := Int.lt_of_lt_of_le (Int.mul_pos x.pos y.pos) h
  have := Int.lt_of_mul_lt_mul_left
    (show k*0<k*(y.v*x.d-x.v*y.d) by rw [Int.mul_zero];exact a) (Int.le_of_lt hk)
  omega

theorem disjoint (s : Supply F) (a : Lower F p) (b : Upper F p) : False := by
  obtain ⟨k,t,n,l⟩ := a
  obtain ⟨j,w,m,u⟩ := b
  obtain ⟨v,h⟩ := s (max n m)
  exact Int.lt_irrefl _ (Int.lt_trans (pos t (l v (lower_cutoff (Nat.le_max_left _ _) h)))
    (pos w (u v (lower_cutoff (Nat.le_max_right _ _) h))))

theorem located (s : Supply F) (c : Cauchy F) (h : p.v*q.d<q.v*p.d) :
    Lower F p ∨ Upper F q := by
  let K := p.d*q.d
  have hk : 0<K := Int.mul_pos p.pos q.pos
  have e : Sep K p q := by
    have e := Int.mul_le_mul_of_nonneg_left (show 1≤q.v*p.d-p.v*q.d by omega) (Int.le_of_lt hk)
    rwa [Int.mul_one] at e
  obtain ⟨n,t⟩ := c (2*(2*K)) (by omega)
  obtain ⟨z,w⟩ := s n
  rcases split e z with g|g
  · exact .inl ⟨_,by show 0<2*(2*K);omega,n,fun v a =>
      (split g v).resolve_right (t z v w a)⟩
  · exact .inr ⟨_,by show 0<2*(2*K);omega,n,fun v a =>
      (split g v).resolve_left (t v z a w)⟩

theorem lower_transfer (s : Supply F) (c : Below F G) (a : Lower F p) : Lower G p := by
  obtain ⟨k,t,n,h⟩ := a
  obtain ⟨m,g⟩ := c (2*k) (by omega)
  obtain ⟨v,w⟩ := s (max n m)
  exact ⟨2*k,by omega,m,fun y z =>
    (split (h v (lower_cutoff (Nat.le_max_left _ _) w)) y).resolve_right
      (g v y (lower_cutoff (Nat.le_max_right _ _) w) z)⟩

def mid (x y : Value) : Value :=
  ⟨x.v*y.d+y.v*x.d,2*(x.d*y.d),
    Int.mul_pos (by decide) (Int.mul_pos x.pos y.pos)⟩

theorem halve (h : Sep k x y) : Sep (2*k) x (mid x y) ∧ Sep (2*k) (mid x y) y := by
  have a := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt x.pos)
  have b := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt y.pos)
  simp only [Sep,mid,show (2:Int)=1+1 by rfl,Int.mul_one,Int.one_mul,Int.mul_sub,Int.sub_mul,Int.add_mul,Int.mul_add,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at a b ⊢
  constructor <;> omega

theorem compare_iff (s : Supply F) (t : Supply G) (c : Cauchy F) (d : Cauchy G) :
    Below F G ↔ (∀ p, Lower F p → Lower G p) := by
  refine ⟨fun _h _ => lower_transfer s _h,?_⟩
  intro inc k hk
  obtain ⟨n,h⟩ := c (2*(2*k)) (by omega)
  obtain ⟨m,g⟩ := d (2*(2*k)) (by omega)
  refine ⟨max n m,?_⟩
  intro x y a b bad
  obtain ⟨l,u⟩ := halve bad
  have L : Lower F (mid y x) := ⟨2*(2*k),by omega,n,fun v z =>
    (split u v).resolve_right (h x v (lower_cutoff (Nat.le_max_left _ _) a) z)⟩
  have U : Upper G (mid y x) := ⟨2*(2*k),by omega,m,fun v z =>
    (split l v).resolve_left (g v y z (lower_cutoff (Nat.le_max_right _ _) b))⟩
  exact disjoint t (inc _ L) U

theorem same_iff (s : Supply F) (t : Supply G) (c : Cauchy F) (d : Cauchy G) :
    (Below F G ∧ Below G F) ↔ (∀ p, Lower F p ↔ Lower G p) := by
  rw [compare_iff s t c d,compare_iff t s d c]
  exact ⟨fun h p => ⟨h.1 p,h.2 p⟩,fun h => ⟨fun p => (h p).mp,fun p => (h p).mpr⟩⟩

#print axioms located
#print axioms disjoint
#print axioms compare_iff
#print axioms same_iff
end RelationalTail
