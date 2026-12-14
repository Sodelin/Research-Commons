import RelationalTail
set_option autoImplicit false
namespace CutShape
open ModulusZone RelationalTail

def le (x y : Value) : Prop := x.v*y.d≤y.v*x.d
def lt (x y : Value) : Prop := x.v*y.d<y.v*x.d

def opposite (x : Value) : Value := ⟨-x.v,x.d,x.pos⟩

private theorem negSep {k : Int} {x y : Value} :
    RelationalTail.Sep k (opposite y) (opposite x) ↔ RelationalTail.Sep k x y := by
  unfold RelationalTail.Sep opposite
  dsimp only
  rw [Int.neg_mul,Int.neg_mul,Int.mul_comm y.d x.d]
  rw [show ∀ a b : Int, -a- -b=b-a by intro a b; omega]

private theorem moveLeft {p q x : Value} {k : Int} (hk : 0<k)
    (h : le p q) (s : RelationalTail.Sep k q x) : RelationalTail.Sep k p x := by
  have a := Int.mul_le_mul_of_nonneg_right h
    (Int.le_of_lt (Int.mul_pos hk x.pos))
  have b := Int.mul_le_mul_of_nonneg_right s (Int.le_of_lt p.pos)
  unfold RelationalTail.Sep
  apply Int.le_of_mul_le_mul_right _ q.pos
  unfold le at a
  unfold RelationalTail.Sep at b
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at a b ⊢
  omega

theorem lower_closed {R : Family} {p q : Value}
    (h : le p q) (qLess : Lower R q) : Lower R p := by
  obtain ⟨k,hk,n,t⟩ := qLess
  exact ⟨k,hk,n,fun _ late => moveLeft hk h (t _ late)⟩

theorem upper_closed {R : Family} {p q : Value}
    (h : le p q) (pMore : Upper R p) : Upper R q := by
  obtain ⟨k,hk,n,t⟩ := pMore
  have e : le (opposite q) (opposite p) := by
    unfold le opposite at *
    dsimp only
    rw [Int.neg_mul,Int.neg_mul]
    omega
  exact ⟨k,hk,n,fun _ late => negSep.mp (moveLeft hk e (negSep.mpr (t _ late)))⟩

def stepUp (p : Value) (k : Int) (hk : 0<k) : Value :=
  ⟨2*k*p.v+p.d,2*k*p.d,Int.mul_pos (Int.mul_pos (by decide) hk) p.pos⟩

theorem stepUp_gt (p : Value) (k : Int) (hk : 0<k) : lt p (stepUp p k hk) := by
  unfold lt stepUp
  dsimp only
  have a := Int.mul_pos p.pos p.pos
  rw [Int.add_mul]
  simp only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at a ⊢
  omega

private theorem afterStep {p x : Value} {k : Int} (hk : 0<k) (s : RelationalTail.Sep k p x) :
    RelationalTail.Sep (2*k) (stepUp p k hk) x := by
  have h := Int.mul_le_mul_of_nonneg_left s (Int.le_of_lt (Int.mul_pos (show (0:Int)<4 by decide) hk))
  unfold RelationalTail.Sep at h ⊢
  unfold stepUp
  dsimp only at h ⊢
  simp only [show (4:Int)=2*2 by rfl,show (2:Int)=1+1 by rfl,
    Int.add_mul,Int.mul_add,Int.mul_sub,Int.sub_mul,Int.mul_one,Int.one_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at h ⊢
  omega

theorem lower_round {R : Family} {p : Value} (h : Lower R p) :
    ∃ q, lt p q ∧ Lower R q := by
  obtain ⟨k,hk,n,t⟩ := h
  exact ⟨stepUp p k hk,stepUp_gt p k hk,2*k,by omega,n,
    fun _ late => afterStep hk (t _ late)⟩

theorem upper_round {R : Family} {p : Value} (h : Upper R p) :
    ∃ q, lt q p ∧ Upper R q := by
  obtain ⟨k,hk,n,t⟩ := h
  let up := stepUp (opposite p) k hk
  have z : lt (opposite up) p := by
    have h' := stepUp_gt (opposite p) k hk
    change lt (opposite p) up at h'
    unfold lt opposite at *
    dsimp only at h' ⊢
    rw [Int.neg_mul] at h' ⊢
    omega
  refine ⟨opposite up,z,2*k,by omega,n,?_⟩
  intro x h'
  have c := afterStep hk (negSep.mpr (t x h'))
  change RelationalTail.Sep (2*k) up (opposite x) at c
  have d := negSep.mpr c
  unfold RelationalTail.Sep opposite at d ⊢
  simpa only [Int.neg_neg] using d

private def move (x : Value) (z : Int) : Value := ⟨x.v+z*x.d,x.d,x.pos⟩

theorem inhabited {R : Family} (s : Supply R) (c : Cauchy R) :
    (∃ p, Lower R p) ∧ (∃ q, Upper R q) := by
  obtain ⟨n,h⟩ := c 1 (by decide)
  obtain ⟨a,ha⟩ := s n
  constructor
  · refine ⟨move a (-2),1,by decide,n,?_⟩
    intro x hx
    have t := h a x ha hx
    change ¬x.d*a.d≤1*(a.v*x.d-x.v*a.d) at t
    change a.d*x.d≤1*(x.v*a.d-(a.v+(-2)*a.d)*x.d)
    rw [Int.one_mul,Int.add_mul,Int.neg_mul,Int.neg_mul,Int.mul_assoc] at *
    rw [Int.mul_comm x.d a.d] at t
    omega
  · refine ⟨move a 2,1,by decide,n,?_⟩
    intro x hx
    have t := h x a hx ha
    change ¬a.d*x.d≤1*(x.v*a.d-a.v*x.d) at t
    change x.d*a.d≤1*((a.v+2*a.d)*x.d-x.v*a.d)
    rw [Int.one_mul] at t ⊢
    rw [Int.add_mul,Int.mul_assoc,Int.mul_comm x.d a.d]
    omega

theorem separated {R : Family} (s : Supply R) {p q : Value}
    (l : Lower R p) (u : Upper R q) : lt p q := by
  unfold lt
  apply Int.lt_of_not_ge
  intro h
  exact disjoint s (lower_closed (show le q p from h) l) u

-- Raw rational representations need not be identical to transport a test.
theorem same_lower {R : Family} {p q : Value} (h : p.v*q.d=q.v*p.d) :
    Lower R p ↔ Lower R q :=
  ⟨lower_closed (show le q p from by unfold le; omega),
    lower_closed (show le p q from by unfold le; omega)⟩

theorem same_upper {R : Family} {p q : Value} (h : p.v*q.d=q.v*p.d) :
    Upper R p ↔ Upper R q :=
  ⟨upper_closed (show le p q from by unfold le; omega),
    upper_closed (show le q p from by unfold le; omega)⟩

structure IsCut (R : Family) : Prop where
  inhabited_lower : ∃ p, Lower R p
  inhabited_upper : ∃ q, Upper R q
  closed_lower : ∀ p q, le p q → Lower R q → Lower R p
  closed_upper : ∀ p q, le p q → Upper R p → Upper R q
  rounded_lower : ∀ p, Lower R p → ∃ q, lt p q ∧ Lower R q
  rounded_upper : ∀ p, Upper R p → ∃ q, lt q p ∧ Upper R q
  separated : ∀ p q, Lower R p → Upper R q → lt p q
  located : ∀ p q, lt p q → Lower R p ∨ Upper R q

theorem cut {R : Family} (s : Supply R) (c : Cauchy R) : IsCut R := by
  obtain ⟨l,u⟩ := inhabited s c
  exact ⟨l,u,fun _ _ => lower_closed,fun _ _ => upper_closed,
    fun _ => lower_round,fun _ => upper_round,
    fun _ _ => separated s,fun _ _ => RelationalTail.located s c⟩

#print axioms cut
#print axioms same_lower
#print axioms same_upper
#print axioms lower_closed
#print axioms upper_closed
#print axioms lower_round
#print axioms upper_round
#print axioms inhabited
end CutShape
