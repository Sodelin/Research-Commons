import RelationalTail
set_option autoImplicit false
namespace MovingAudit
open ModulusZone RelationalTail SignedOrderCore
abbrev Rows := Nat → Family

-- Every row and table index beyond the common cutoff. The two indices
-- need not agree, nor is any table selected.
def raw (R : Rows) : Family := fun n x => ∃ i, n≤i ∧ Late (R i) n x

-- Choose distinct inner cutoffs after fixing the two outer rows.
def settled (R : Rows) := ∀ k : Int, 0<k → ∃ n : Nat,
  ∀ i j : Nat, n≤i → n≤j → ∃ m l : Nat, ∀ x y,
    Late (R i) m x → Late (R j) l y → ¬Sep k y x

-- A single within-row cutoff works throughout the outer tail.
def uniform (R : Rows) := ∀ k : Int, 0<k → ∃ n : Nat,
  ∀ i : Nat, n≤i → ∀ x y, Late (R i) n x → Late (R i) n y → ¬Sep k y x

variable {R : Rows}

theorem raw_late {n : Nat} {x : Value} : Late (raw R) n x ↔ raw R n x := by
  constructor
  · rintro ⟨j,a,i,b,h⟩
    exact ⟨i,Nat.le_trans a b,lower_cutoff a h⟩
  · exact fun h => ⟨n,Nat.le_refl _,h⟩

theorem raw_supply (s : ∀ i, Supply (R i)) : Supply (raw R) := by
  intro n
  obtain ⟨x,h⟩ := s n n
  exact ⟨x,raw_late.mpr ⟨n,Nat.le_refl _,h⟩⟩

theorem criterion (s : ∀ i, Supply (R i)) :
    Cauchy (raw R) ↔ settled R ∧ uniform R := by
  constructor
  · intro h
    constructor
    · intro k hk
      obtain ⟨n,t⟩ := h k hk
      exact ⟨n,fun i j a b => ⟨n,n,fun x y l r =>
        t x y (raw_late.mpr ⟨i,a,l⟩) (raw_late.mpr ⟨j,b,r⟩)⟩⟩
    · intro k hk
      obtain ⟨n,t⟩ := h k hk
      exact ⟨n,fun i a x y l r => t x y (raw_late.mpr ⟨i,a,l⟩) (raw_late.mpr ⟨i,a,r⟩)⟩
  · rintro ⟨d,c⟩ k hk
    have p := mulPos (positive 1) hk
    have q := mulPos (positive 1) p
    obtain ⟨n,a⟩ := d _ q
    obtain ⟨m,b⟩ := c _ p
    obtain ⟨l,e⟩ := c _ q
    let M := n+(m+l)
    have nm : n≤M := Nat.le_add_right _ _
    have mm : m≤M := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have lm : l≤M := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    refine ⟨M,?_⟩
    intro x y hx hy bad
    obtain ⟨i,hi,hx⟩ := raw_late.mp hx
    obtain ⟨j,hj,hy⟩ := raw_late.mp hy
    obtain ⟨v,w,t⟩ := a i j (Nat.le_trans nm hi) (Nat.le_trans nm hj)
    obtain ⟨u,hu⟩ := s i (v+m)
    obtain ⟨z,hz⟩ := s j (w+l)
    have xu := b i (Nat.le_trans mm hi) x u (lower_cutoff mm hx)
      (lower_cutoff (Nat.le_add_left _ _) hu)
    have zy := e j (Nat.le_trans lm hj) z y (lower_cutoff (Nat.le_add_left _ _) hz)
      (lower_cutoff lm hy)
    have uz := t u z (lower_cutoff (Nat.le_add_right _ _) hu)
      (lower_cutoff (Nat.le_add_right _ _) hz)
    exact uz ((split ((split bad u).resolve_right xu) z).resolve_left zy)

-- Each row descends to the identical singleton at i+1. Until then
-- both 0 and 1 are admissible. This is an abstract nested relation.
def zero : Value := ⟨0,1,positive 0⟩
def one : Value := ⟨1,1,positive 0⟩
def lag : Rows := fun i n x => x=zero ∨ (n≤i ∧ x=one)

theorem lag_supply (i : Nat) : Supply (lag i) :=
  fun n => ⟨zero,n,Nat.le_refl _,.inl rfl⟩

theorem lag_settles {x : Value} {i : Nat} : Late (lag i) (i+1) x ↔ x=zero := by
  constructor
  · rintro ⟨m,a,b|⟨t,_⟩⟩
    · exact b
    · exact False.elim (Nat.not_succ_le_self i (Nat.le_trans a t))
  · exact fun h => ⟨i+1,Nat.le_refl _,.inl h⟩

theorem lag_independent : settled lag := by
  intro k hk
  refine ⟨0,?_⟩
  intro i j _ _
  refine ⟨i+1,j+1,?_⟩
  intro x y h g bad
  rw [lag_settles.mp h,lag_settles.mp g] at bad
  exact noLt (refl _) (pos hk bad)

theorem diagonal_fails : ¬Cauchy (fun i => lag i i) := by
  intro h
  obtain ⟨n,t⟩ := h 1 (positive 0)
  exact t one zero ⟨n,Nat.le_refl _,.inr ⟨Nat.le_refl _,rfl⟩⟩
    ⟨n,Nat.le_refl _,.inl rfl⟩ (by unfold RelationalTail.Sep zero one;decide)

theorem lag_not_uniform : ¬uniform lag := by
  intro c
  obtain ⟨n,t⟩ := c 1 (positive 0)
  exact t n (Nat.le_refl _) one zero ⟨n,Nat.le_refl _,.inr ⟨Nat.le_refl _,rfl⟩⟩
    ⟨n,Nat.le_refl _,.inl rfl⟩ (by unfold RelationalTail.Sep zero one;decide)

theorem lag_raw_fails : ¬Cauchy (raw lag) :=
  fun h => lag_not_uniform ((criterion lag_supply).mp h).2

-- Literal diagonal success alone need not control the whole common tail.
def early : Rows := fun i n x => x=zero ∨ (n<i ∧ x=one)

theorem diagonal_weaker :
    Cauchy (fun i => early i i) ∧ ¬Cauchy (raw early) := by
  have diag {i x} (h : early i i x) : x=zero :=
    h.resolve_right (fun e => Nat.lt_irrefl i e.1)
  constructor
  · intro k hk
    refine ⟨0,?_⟩
    rintro x y ⟨i,_,a⟩ ⟨j,_,b⟩ bad
    rw [diag a,diag b] at bad
    exact noLt (refl _) (pos hk bad)
  · intro h
    obtain ⟨n,t⟩ := h 1 (positive 0)
    have l : raw early n one :=
      ⟨n+1,Nat.le_succ n,n,Nat.le_refl _,.inr ⟨Nat.lt_succ_self _,rfl⟩⟩
    have r : raw early n zero := ⟨n,Nat.le_refl _,n,Nat.le_refl _,.inl rfl⟩
    exact t one zero (raw_late.mpr l) (raw_late.mpr r)
      (by unfold RelationalTail.Sep zero one;decide)

#print axioms diagonal_weaker
#print axioms raw_late
#print axioms raw_supply
#print axioms criterion
#print axioms lag_supply
#print axioms lag_settles
#print axioms lag_independent
#print axioms diagonal_fails
#print axioms lag_not_uniform
#print axioms lag_raw_fails
end MovingAudit
