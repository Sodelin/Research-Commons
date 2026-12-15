import LedgerZeroCellDelete
set_option autoImplicit false
namespace LedgerNormalizeNative
open ModulusZone (Value)
open CoordinateStocks (Native)
open AdjacentSplice (read Same)
open ArbitraryTag (Table)
open LedgerZeroCellDelete (nextIndex drop dropped read_preserved)
open LedgerPartitionSupport (vertex Covered)
open LedgerPaddingSupport (HasTag)
open SignedOrderCore PairArithmetic

def Positive (p : Native) := ∀ i, i<p.last → p.node i<p.node (i+1)
def PositiveCover (G : Value → Value → Prop) (p : Native) :=
  ∀ i, i<p.last → p.node i<p.node (i+1) → HasTag G (vertex p i) (vertex p (i+1))

structure Normalized (p : Native) where
  grid : Native
  index : Nat → Nat
  stock : grid.stock=p.stock
  start : grid.node 0=p.node 0
  finish : grid.node grid.last=p.node p.last
  positive : Positive grid
  visited : ∀ j, j<grid.last → index j<p.last ∧
    grid.node j=p.node (index j) ∧ grid.node (j+1)=p.node (index j+1)
  preserves : ∀ i, i<p.last → p.node i<p.node (i+1) → ∃ j, j<grid.last ∧ index j=i
  orderedIndex : ∀ i j, i<j → index i<index j
  tables : ∀ (G : Value → Value → Prop) (A : Table G p),
    ∃ B : Table G grid, read B=read A ∧
      ∀ j, j<grid.last → B.tag j=A.tag (index j) ∧ B.val j=A.val (index j)

private theorem early {i j : Nat} (h : j<i) : nextIndex i j=j := if_pos h
private theorem late {i j : Nat} (h : i≤j) : nextIndex i j=j+1 := if_neg (Nat.not_lt_of_ge h)

private theorem index_valid {i j n : Nat} (h : j<n) : nextIndex i j<n+1 := by
  by_cases e : j<i
  · rw [early e]
    exact Nat.lt_trans h (Nat.lt_succ_self _)
  rw [late (Nat.le_of_not_gt e)]
  exact Nat.succ_lt_succ h

private theorem endpoint {p : Native} {i : Nat} (z : p.node i=p.node (i+1)) (j : Nat) :
    p.node (nextIndex i (j+1))=p.node (nextIndex i j+1) := by
  by_cases h : j<i
  · rw [early h]
    cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with
    | inl e =>
      change j+1=i at e
      rw [e,late (Nat.le_refl i),←z]
    | inr e => rw [early e]
  have a := Nat.le_of_not_gt h
  rw [late a,late (Nat.le_trans a (Nat.le_succ j))]

private theorem index_order (i j k : Nat) (h : j<k) : nextIndex i j<nextIndex i k := by
  by_cases t : k<i
  · rw [early (Nat.lt_trans h t),early t]
    exact h
  have w := Nat.le_of_not_gt t
  rw [late w]
  by_cases a : j<i
  · rw [early a]
    exact Nat.lt_trans h (Nat.lt_succ_self _)
  rw [late (Nat.le_of_not_gt a)]
  exact Nat.succ_lt_succ h

private theorem scan (p : Native) (n : Nat) :
    (∀ j,j<n → p.node j≠p.node (j+1)) ∨
      ∃ j, j<n ∧ p.node j=p.node (j+1) := by
  induction n with
  | zero => exact .inl (fun j h=>False.elim (Nat.not_lt_zero _ h))
  | succ n ih =>
    rcases ih with l|⟨j,h,e⟩
    · by_cases ee : p.node n=p.node (n+1)
      · exact .inr ⟨n,Nat.lt_succ_self _,ee⟩
      refine .inl (fun j h=>?_ )
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
      | inl k => exact k.symm ▸ ee
      | inr k => exact l j k
    exact .inr ⟨j,Nat.lt_trans h (Nat.lt_succ_self _),e⟩

private def identity (p : Native) (h : Positive p) : Normalized p :=
  ⟨p,id,rfl,rfl,rfl,h,fun _ j=>⟨j,rfl,rfl⟩,fun i hi _=>⟨i,hi,rfl⟩,
    fun _ _ t=>t,fun _ A=>⟨A,rfl,fun _ _=>⟨rfl,rfl⟩⟩⟩

private def extend {p : Native} {i n : Nat} (h : p.last=n+1) (z : p.node i=p.node (i+1))
    (k : i≤n) (v : Normalized (drop p i n h z)) : Normalized p := by
  have fst : (drop p i n h z).node 0=p.node 0 := by
    change p.node (nextIndex i 0)=p.node 0
    cases i with
    | zero => rw [late (Nat.le_refl _),←z]
    | succ i => rw [early (Nat.zero_lt_succ _)]
  have lst : (drop p i n h z).node (drop p i n h z).last=p.node p.last := by
    change p.node (nextIndex i n)=p.node p.last
    rw [late k,h]
  refine ⟨v.grid,fun j=>nextIndex i (v.index j),v.stock,v.start.trans fst,v.finish.trans lst,v.positive,
    ?_,?_,fun _ _ e=>index_order i _ _ (v.orderedIndex _ _ e),?_⟩
  · intro j hj
    obtain ⟨jv,a,b⟩ := v.visited j hj
    exact ⟨h.symm ▸ index_valid jv,a,b.trans (endpoint z _)⟩
  · intro j jv pos
    have jn : j<n+1 := h ▸ jv
    have idx : ∃ k', k'<n ∧ nextIndex i k'=j := by
      cases Nat.lt_trichotomy j i with
      | inl e => exact ⟨j,Nat.lt_of_lt_of_le e k,early e⟩
      | inr e =>
        cases e with
        | inl e =>
          subst j
          rw [z] at pos
          exact False.elim (noLt (refl _) pos)
        | inr e =>
          cases j with
          | zero => exact False.elim (Nat.not_lt_zero i e)
          | succ m => exact ⟨m,Nat.lt_of_succ_lt_succ jn,late (Nat.le_of_lt_succ e)⟩
    obtain ⟨m,mn,e⟩ := idx
    have mp : (drop p i n h z).node m<(drop p i n h z).node (m+1) := by
      change p.node (nextIndex i m)<p.node (nextIndex i (m+1))
      rw [endpoint z,e]
      exact pos
    obtain ⟨t,th,te⟩ := v.preserves m mn mp
    exact ⟨t,th,(congrArg (nextIndex i) te).trans e⟩
  intro G A
  obtain ⟨B,e,f⟩ := v.tables G (dropped A h z)
  exact ⟨B,e.trans (read_preserved A h z k),f⟩

theorem normalize (p : Native) : Nonempty (Normalized p) := by
  have go (n : Nat) (p : Native) (h : p.last=n) : Nonempty (Normalized p) := by
    induction n generalizing p with
    | zero =>
      exact ⟨identity p (fun j e=>False.elim (Nat.not_lt_zero _ (h ▸ e)))⟩
    | succ n ih =>
      rcases scan p (n+1) with l|⟨i,v,z⟩
      · exact ⟨identity p (fun j jh => by
          have t := p.ordered j jh
          by_cases f : p.node j<p.node (j+1)
          · exact f
          exact False.elim (l j (h ▸ jh) (anti t (order f))))⟩
      obtain ⟨w⟩ := ih (drop p i n h z) rfl
      exact ⟨extend h z (Nat.le_of_lt_succ v) w⟩
  exact go p.last p rfl

theorem support_exact {G : Value → Value → Prop} {p : Native} (r : Normalized p) :
    Covered G r.grid ↔ PositiveCover G p := by
  have same {i j : Nat} (e : r.grid.node j=p.node i) :
      Same (vertex r.grid j) (vertex p i) := by
    change r.grid.node j*p.stock=p.node i*r.grid.stock
    rw [e,r.stock]
  have transfer {a b c d : Value} (e : Same a c) (f : Same b d) (h : HasTag G a b) :
      HasTag G c d := by
    obtain ⟨x,y,l,u,g⟩ := h
    exact ⟨x,y,GaugeReplay.carryLe e rfl l,GaugeReplay.carryLe rfl f u,g⟩
  constructor
  · intro h i hi pos
    obtain ⟨j,hj,ji⟩ := r.preserves i hi pos
    obtain ⟨k,l,m⟩ := r.visited j hj
    rw [ji] at l m
    exact transfer (same l) (same m) (h j hj)
  intro h j hj
  obtain ⟨hi,l,m⟩ := r.visited j hj
  have q := r.positive j hj
  rw [l,m] at q
  exact transfer (same l).symm (same m).symm (h _ hi q)

#print axioms normalize
#print axioms support_exact
end LedgerNormalizeNative
