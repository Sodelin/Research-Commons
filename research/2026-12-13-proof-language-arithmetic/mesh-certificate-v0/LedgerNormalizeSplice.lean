import LedgerNormalizeUnique
set_option autoImplicit false
namespace LedgerNormalizeSplice
open CoordinateStocks (Native)
open AdjacentSplice (Adj Sat joined splice read glue nodes exact_join)
open LedgerNormalizeNative (Normalized)
open ArbitraryTag (Table)
open SignedOrderCore PairArithmetic

private theorem raw_left {p q : Native} (a : Adj p q) {i : Nat} (h : i≤p.last) :
    (joined a).node i=p.node i*q.stock := by
  change glue p.last (fun k=>p.node k*q.stock) (fun k=>q.node k*p.stock) i=_
  cases Nat.eq_or_lt_of_le h with
  | inl e =>
    subst i
    rw [glue,if_neg (Nat.lt_irrefl _),Nat.sub_self]
    exact a.symm
  | inr e => rw [glue,if_pos e]

private theorem raw_right {p q : Native} (a : Adj p q) (i : Nat) :
    (joined a).node (p.last+i)=q.node i*p.stock := by
  change glue p.last (fun k=>p.node k*q.stock) (fun k=>q.node k*p.stock) (p.last+i)=_
  have can (n b c : Nat) (e : n+b=n+c) : b=c := by
    induction n with
    | zero => rw [Nat.zero_add,Nat.zero_add] at e; exact e
    | succ n ih =>
      rw [Nat.succ_add,Nat.succ_add] at e
      exact ih (Nat.succ.inj e)
  have e := can p.last _ _ (cut (Nat.le_add_right p.last i))
  rw [glue,if_neg (Nat.not_lt_of_ge (Nat.le_add_right _ _)),e]

private theorem normAdj {p q : Native} (a : Adj p q) (u : Normalized p) (v : Normalized q) :
    Adj u.grid v.grid := by
  change u.grid.node u.grid.last*v.grid.stock=v.grid.node 0*u.grid.stock
  rw [u.finish,v.start,u.stock,v.stock]
  exact a

private theorem positive_left {p q : Native} (a : Adj p q) {i : Nat} (h : i<p.last) :
    (joined a).node i<(joined a).node (i+1) ↔ p.node i<p.node (i+1) := by
  rw [raw_left a (Nat.le_of_lt h),raw_left a h,timesComm (p.node i),timesComm (p.node (i+1))]
  exact ⟨ltUnscale q.stockPos,ltScale q.stockPos⟩

private theorem positive_right {p q : Native} (a : Adj p q) (i : Nat) :
    (joined a).node (p.last+i)<(joined a).node (p.last+i+1) ↔ q.node i<q.node (i+1) := by
  rw [Nat.add_assoc,raw_right a i,raw_right a (i+1),timesComm (q.node i),timesComm (q.node (i+1))]
  exact ⟨ltUnscale p.stockPos,ltScale p.stockPos⟩

theorem left_cell {p q : Native} (a : Adj p q) (u : Normalized p)
    (w : Normalized (joined a)) (i : Nat) (h : i<u.grid.last) :
    ∃ j, j<w.grid.last ∧ w.index j=u.index i := by
  obtain ⟨r,s,t⟩ := u.visited i h
  have f := u.positive i h
  rw [s,t] at f
  exact w.preserves _ (Nat.lt_of_lt_of_le r (Nat.le_add_right _ _)) ((positive_left a r).mpr f)

theorem right_cell {p q : Native} (a : Adj p q) (v : Normalized q)
    (w : Normalized (joined a)) (i : Nat) (h : i<v.grid.last) :
    ∃ j, j<w.grid.last ∧ w.index j=p.last+v.index i := by
  obtain ⟨r,s,t⟩ := v.visited i h
  have f := v.positive i h
  rw [s,t] at f
  exact w.preserves _ (Nat.add_lt_add_left r _) ((positive_right a _).mpr f)

theorem all_cells {p q : Native} (a : Adj p q) (u : Normalized p) (v : Normalized q)
    (w : Normalized (joined a)) (j : Nat) (h : j<w.grid.last) :
    (∃ i,i<u.grid.last ∧ w.index j=u.index i) ∨
      (∃ i,i<v.grid.last ∧ w.index j=p.last+v.index i) := by
  obtain ⟨r,l,s⟩ := w.visited j h
  have ww := w.positive j h
  rw [l,s] at ww
  cases Nat.lt_or_ge (w.index j) p.last with
  | inl ppos =>
    obtain ⟨i,t,e⟩ := u.preserves _ ppos ((positive_left a ppos).mp ww)
    exact .inl ⟨i,t,e.symm⟩
  | inr right =>
    let k := w.index j-p.last
    have eq : p.last+k=w.index j := cut right
    have qpos : k<q.last := Nat.lt_of_add_lt_add_left (by rw [eq]; exact r)
    rw [←eq] at ww
    obtain ⟨i,t,e⟩ := v.preserves _ qpos ((positive_right a k).mp ww)
    exact .inr ⟨i,t,eq.symm.trans (congrArg (fun x=>p.last+x) e.symm)⟩

/-- Every left surviving original position precedes every right one,
    independently of which normalization/deletion sequence was used. -/
theorem left_before_right {p q : Native} {a : Adj p q} (u : Normalized p) (v : Normalized q)
    (w : Normalized (joined a)) {i j l r : Nat} (hi : i<u.grid.last)
    (hl : w.index l=u.index i) (hr : w.index r=p.last+v.index j) :
    l<r := by
  have h : w.index l<w.index r := by
    rw [hl,hr]
    exact Nat.lt_of_lt_of_le (u.visited i hi).1 (Nat.le_add_right _ _)
  cases Nat.lt_or_ge l r with
  | inl e => exact e
  | inr e =>
    cases Nat.eq_or_lt_of_le e with
    | inl e' => rw [e'] at h; exact False.elim (Nat.lt_irrefl _ h)
    | inr e' => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt (w.orderedIndex _ _ e')) h)

private theorem budget (x y : Int) : ∃ h,x≤h∧y≤h := by
  by_cases e : x≤y
  · exact ⟨y,e,refl _⟩
  exact ⟨x,refl _,order (fun f=>e (weak f))⟩

/-- One may run actual table normalization before splicing or after.
    Readouts are literally identical, including rational stock spellings. -/
theorem splice_preserves_read {G : ModulusZone.Value → ModulusZone.Value → Prop}
    {p q : Native} (a : Adj p q) (u : Normalized p) (v : Normalized q) (w : Normalized (joined a))
    (A : Table G p) (B : Table G q) (W : Int) (l : A.h*q.stock≤W) (r : B.h*p.stock≤W) :
    ∃ (C : Table G u.grid) (D : Table G v.grid) (V : Int)
      (x : C.h*v.grid.stock≤V) (y : D.h*u.grid.stock≤V) (E : Table (Sat G) w.grid),
      read C=read A ∧ read D=read B ∧
      read E=read (splice (normAdj a u v) C D V x y) := by
  obtain ⟨C,e,_⟩ := u.tables G A
  obtain ⟨D,f,_⟩ := v.tables G B
  obtain ⟨V,x,y⟩ := budget (C.h*v.grid.stock) (D.h*u.grid.stock)
  obtain ⟨E,eq,_⟩ := w.tables (Sat G) (splice a A B W l r)
  refine ⟨C,D,V,x,y,E,e,f,?_⟩
  rw [eq,exact_join a A B W l r,exact_join (normAdj a u v) C D V x y,e,f]

#print axioms left_cell
#print axioms right_cell
#print axioms all_cells
#print axioms left_before_right
#print axioms splice_preserves_read
end LedgerNormalizeSplice
