import RelationalTail
set_option autoImplicit false
namespace JoinAudit
open RelationalTail ModulusZone SignedOrderCore

-- The two late indices may be different, both chosen after the cutoff.
def OftenClose (F G : Family) := ∀ (n : Nat) (k : Int), 0<k →
  ∃ x y, Late F n x ∧ Late G n y ∧ ¬Sep k x y ∧ ¬Sep k y x

variable {F G : Family}

theorem one_way (c : Cauchy F) (d : Cauchy G) (h : OftenClose F G) : Below F G := by
  intro k hk
  have t : 0<2*k := mulPos (positive 1) hk
  have v : 0<2*(2*k) := mulPos (positive 1) t
  obtain ⟨n,f⟩ := c _ v
  obtain ⟨m,g⟩ := d _ t
  obtain ⟨a,b,ha,hb,_,p⟩ := h (n+m) _ v
  refine ⟨n+m,?_⟩
  intro x y hx hy bad
  have u := (split bad b).resolve_left (g b y (lower_cutoff (Nat.le_add_left _ _) hb)
    (lower_cutoff (Nat.le_add_left _ _) hy))
  exact f x a (lower_cutoff (Nat.le_add_right _ _) hx)
    (lower_cutoff (Nat.le_add_right _ _) ha) ((split u a).resolve_left p)

theorem close_iff (s : Supply F) (t : Supply G) (c : Cauchy F) (d : Cauchy G) :
    OftenClose F G ↔ (∀ p, Lower F p ↔ Lower G p) := by
  constructor
  · intro h
    apply (same_iff s t c d).mp
    refine ⟨one_way c d h,one_way d c ?_⟩
    intro n k hk
    obtain ⟨a,b,ha,hb,p,q⟩ := h n k hk
    exact ⟨b,a,hb,ha,q,p⟩
  · intro eq n k hk
    obtain ⟨f,g⟩ := (same_iff s t c d).mpr eq
    obtain ⟨i,a⟩ := f k hk
    obtain ⟨j,b⟩ := g k hk
    obtain ⟨x,hx⟩ := s (n+(i+j))
    obtain ⟨y,hy⟩ := t (n+(i+j))
    have u := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_left (i+j) n)
    have v := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_left (i+j) n)
    exact ⟨x,y,lower_cutoff (Nat.le_add_right _ _) hx,lower_cutoff (Nat.le_add_right _ _) hy,
      b y x (lower_cutoff v hy) (lower_cutoff v hx), a x y (lower_cutoff u hx) (lower_cutoff u hy)⟩

theorem exact_enough (s : Supply F) (t : Supply G) (c : Cauchy F) (d : Cauchy G)
    (matchLate : ∀ n, ∃ x y, Late F n x ∧ Late G n y ∧ x.v*y.d=y.v*x.d) :
    ∀ p, Lower F p ↔ Lower G p := by
  apply (close_iff s t c d).mp
  intro n k hk
  obtain ⟨x,y,a,b,h⟩ := matchLate n
  exact ⟨x,y,a,b,fun bad => noLt (show y.v*x.d≤x.v*y.d by rw [h]; exact refl _) (pos hk bad),
    fun bad => noLt (show x.v*y.d≤y.v*x.d by rw [h]; exact refl _) (pos hk bad)⟩

def zero : Value := ⟨0,1,positive 0⟩
def one : Value := ⟨1,1,positive 0⟩
def startOnly : Family := fun n x => x=zero ∧ n=0 ∨ x=one ∧ 0<n

theorem not_enough :
    ∃ F G : Family, Supply F ∧ Supply G ∧ Cauchy F ∧ Cauchy G ∧
      (∃ x, F 0 x ∧ G 0 x) ∧ ¬(∀ p, Lower F p ↔ Lower G p) := by
  let F : Family := fun _ x => x=zero
  have s : Supply F := fun n => ⟨zero,n,Nat.le_refl _,rfl⟩
  have t : Supply startOnly := fun n => ⟨one,n+1,Nat.le_succ _,.inr ⟨rfl,Nat.zero_lt_succ n⟩⟩
  have after {x : Value} (h : Late startOnly 1 x) : x=one := by
    obtain ⟨i,hi,c|e⟩ := h
    · exact False.elim (Nat.not_succ_le_zero _ (c.2 ▸ hi))
    · exact e.1
  refine ⟨F,startOnly,s,t,?_,?_,⟨zero,rfl,.inl ⟨rfl,rfl⟩⟩,?_⟩
  · intro k hk
    refine ⟨0,?_⟩
    intro x y a b z
    obtain ⟨_,_,rfl⟩ := a
    obtain ⟨_,_,rfl⟩ := b
    exact noLt (refl _) (pos hk z)
  · intro k hk
    refine ⟨1,?_⟩
    intro x y a b z
    rw [after a,after b] at z
    exact noLt (refl _) (pos hk z)
  · intro eq
    have l : Lower startOnly zero := by
      refine ⟨1,positive 0,1,?_⟩
      intro x h
      rw [after h]
      exact (show Sep 1 zero one by unfold RelationalTail.Sep zero one; decide)
    obtain ⟨k,hk,n,g⟩ := (eq zero).mpr l
    exact noLt (refl _) (pos hk (g zero ⟨n,Nat.le_refl _,rfl⟩))

#print axioms one_way
#print axioms close_iff
#print axioms exact_enough
#print axioms not_enough
end JoinAudit
