import LedgerNormalizeNative
set_option autoImplicit false
namespace LedgerNormalizeUnique
open CoordinateStocks (Native)
open LedgerNormalizeNative (Normalized)
open ArbitraryTag (Table)
open ModulusZone (Value)

private theorem index_le {p : Native} (r : Normalized p) {i j : Nat} (h : i≤j) :
    r.index i≤r.index j := by
  cases Nat.eq_or_lt_of_le h with
  | inl e => rw [e]; exact Nat.le_refl _
  | inr e => exact Nat.le_of_lt (r.orderedIndex _ _ e)

private theorem positive_source {p : Native} (r : Normalized p) {i : Nat} (h : i<r.grid.last) :
    r.index i<p.last ∧ p.node (r.index i)<p.node (r.index i+1) := by
  obtain ⟨hi,l,u⟩ := r.visited i h
  have m := r.positive i h
  rw [l,u] at m
  exact ⟨hi,m⟩

/-- The j-th surviving cell is determined by the original positive-cell
    order, not by the sequence of zero deletions. -/
theorem index_unique {p : Native} (r s : Normalized p) (i : Nat)
    (h : i<r.grid.last) : i<s.grid.last ∧ r.index i=s.index i := by
  have initial (n : Nat) : ∀ i, i<n → i<r.grid.last →
      i<s.grid.last ∧ r.index i=s.index i := by
    induction n with
    | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
    | succ n ih =>
      intro i hi ir
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with
      | inr lt => exact ih i lt ir
      | inl eq =>
        subst i
        obtain ⟨j,jh,je⟩ := s.preserves _ (positive_source r ir).1 (positive_source r ir).2
        have nj : n≤j := by
          by_cases e : j<n
          · have prev := (ih j e (Nat.lt_trans e ir)).2
            have lt := r.orderedIndex j n e
            rw [prev,je] at lt
            exact False.elim (Nat.lt_irrefl _ lt)
          exact Nat.le_of_not_gt e
        have sn : n<s.grid.last := Nat.lt_of_le_of_lt nj jh
        obtain ⟨k,kh,ke⟩ := r.preserves _ (positive_source s sn).1 (positive_source s sn).2
        have nk : n≤k := by
          by_cases e : k<n
          · have prev := (ih k e kh).2
            have lt := s.orderedIndex k n e
            rw [←prev,ke] at lt
            exact False.elim (Nat.lt_irrefl _ lt)
          exact Nat.le_of_not_gt e
        have jn : j=n := by
          cases Nat.eq_or_lt_of_le nj with
          | inl x => exact x.symm
          | inr lt =>
            have bad := s.orderedIndex n j lt
            rw [←ke,je] at bad
            exact False.elim (Nat.not_lt_of_ge (index_le r nk) bad)
        rw [jn] at je
        exact ⟨sn,je.symm⟩
  exact initial (i+1) i (Nat.lt_succ_self _) h

theorem same_count {p : Native} (r s : Normalized p) : r.grid.last=s.grid.last := by
  by_cases h : r.grid.last<s.grid.last
  · exact False.elim (Nat.lt_irrefl _ (index_unique s r _ h).1)
  by_cases e : s.grid.last<r.grid.last
  · exact False.elim (Nat.lt_irrefl _ (index_unique r s _ e).1)
  exact Nat.le_antisymm (Nat.le_of_not_gt e) (Nat.le_of_not_gt h)

theorem same_coordinates {p : Native} (r s : Normalized p) :
    r.grid.stock=s.grid.stock ∧ r.grid.last=s.grid.last ∧
    ∀ i,i≤r.grid.last → r.grid.node i=s.grid.node i := by
  refine ⟨r.stock.trans s.stock.symm,same_count r s,?_⟩
  intro i h
  cases Nat.eq_or_lt_of_le h with
  | inl e =>
    rw [e,same_count r s]
    have left : r.grid.node s.grid.last=p.node p.last := (same_count r s).symm ▸ r.finish
    exact left.trans s.finish.symm
  | inr e =>
    obtain ⟨h',same⟩ := index_unique r s i e
    have a := (r.visited i e).2.1
    rw [same] at a
    exact a.trans (s.visited i h').2.1.symm

def SupportedTable {G : Value → Value → Prop} {p : Native} (A : Table G p)
    (r : Normalized p) (B : Table G r.grid) :=
  ∀ j,j<r.grid.last → B.tag j=A.tag (r.index j) ∧ B.val j=A.val (r.index j)

theorem same_surviving_records {G : Value → Value → Prop} {p : Native} (A : Table G p)
    (r s : Normalized p) (B : Table G r.grid) (C : Table G s.grid)
    (b : SupportedTable A r B) (c : SupportedTable A s C) :
    ∀ i,i<r.grid.last → B.tag i=C.tag i ∧ B.val i=C.val i := by
  intro i h
  obtain ⟨m,e⟩ := index_unique r s i h
  obtain ⟨bt,bv⟩ := b i h
  obtain ⟨ct,cv⟩ := c i m
  rw [e] at bt bv
  exact ⟨bt.trans ct.symm,bv.trans cv.symm⟩

#print axioms index_unique
#print axioms same_count
#print axioms same_coordinates
#print axioms same_surviving_records
end LedgerNormalizeUnique
