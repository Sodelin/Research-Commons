import LedgerNormalizedTree
set_option autoImplicit false
namespace LedgerTreeChecker
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open AdjacentSplice (Same same_trans Sat read)
open LedgerNormalizedTree (Tree realized leaves fold read_fold)
open LedgerNormalizeNative (Normalized normalize)
open LedgerPartitionSupport (vertex)
open ArbitraryTag (Table)
open SignedOrderCore PairArithmetic

structure Claim where
  first : Value
  last : Value
  value : Value

def eqRat (x y : Value) : Bool :=
  decide (x.v*y.d=y.v*x.d)

theorem eq_iff {x y : Value} : eqRat x y=true ↔ Same x y := by
  change decide (x.v*y.d=y.v*x.d)=true ↔ x.v*y.d=y.v*x.d
  exact ⟨of_decide_eq_true,decide_eq_true⟩

/-- A readout certificate needs no normalization witness or deleted-cell
    tag. All tests use the original physical span and ordered leaf fold. -/
def check {G : Value → Value → Prop} {p : Native} (t : Tree G p) (c : Claim) : Bool :=
  eqRat c.first (vertex p 0) && eqRat c.last (vertex p p.last) &&
  eqRat c.value (fold (leaves t))

theorem check_facts {G : Value → Value → Prop} {p : Native} (t : Tree G p) (c : Claim) :
    check t c=true ↔ Same c.first (vertex p 0) ∧ Same c.last (vertex p p.last) ∧
      Same c.value (read (realized t)) := by
  have b (x y : Bool) : (x && y)=true ↔ x=true ∧ y=true := by
    cases x <;> cases y
    · exact ⟨fun h=>Bool.noConfusion h,fun h=>Bool.noConfusion h.1⟩
    · exact ⟨fun h=>Bool.noConfusion h,fun h=>Bool.noConfusion h.1⟩
    · exact ⟨fun h=>Bool.noConfusion h,fun h=>Bool.noConfusion h.2⟩
    exact ⟨fun _=>⟨rfl,rfl⟩,fun _=>rfl⟩
  constructor
  · intro e
    obtain ⟨g,v⟩ := (b _ _).mp e
    obtain ⟨f,l⟩ := (b _ _).mp g
    exact ⟨eq_iff.mp f,eq_iff.mp l,(read_fold t).symm ▸ eq_iff.mp v⟩
  rintro ⟨f,l,v⟩
  exact (b _ _).mpr ⟨(b _ _).mpr ⟨eq_iff.mpr f,eq_iff.mpr l⟩,eq_iff.mpr (read_fold t ▸ v)⟩

def Witness {G : Value → Value → Prop} {p : Native} (t : Tree G p) (c : Claim) :=
  ∃ (r : Normalized p) (U : Table (Sat G) r.grid),
    (∀ j,j<r.grid.last → U.tag j=(realized t).tag (r.index j) ∧
      U.val j=(realized t).val (r.index j)) ∧
    read U=read (realized t) ∧ Same c.first (vertex r.grid 0) ∧
      Same c.last (vertex r.grid r.grid.last) ∧ Same c.value (read U)

private theorem captured_start {p : Native} (r : Normalized p) :
    Same (vertex r.grid 0) (vertex p 0) := by
  change r.grid.node 0*p.stock=p.node 0*r.grid.stock
  rw [r.start,r.stock]

private theorem captured_end {p : Native} (r : Normalized p) :
    Same (vertex r.grid r.grid.last) (vertex p p.last) := by
  change r.grid.node r.grid.last*p.stock=p.node p.last*r.grid.stock
  rw [r.finish,r.stock]

/-- The compact Boolean test is exact, not merely necessary: every
    accepted triple admits a genuine normalized table preserving the
    originally realized surviving tag and ordinate records. -/
theorem physical_iff {G : Value → Value → Prop} {p : Native} (t : Tree G p) (c : Claim) :
    check t c=true ↔ Witness t c := by
  constructor
  · intro h
    obtain ⟨a,b,e⟩ := (check_facts t c).mp h
    obtain ⟨r⟩ := normalize p
    obtain ⟨U,f,u⟩ := r.tables (Sat G) (realized t)
    exact ⟨r,U,u,f,same_trans a (captured_start r).symm,same_trans b (captured_end r).symm,
      f.symm ▸ e⟩
  rintro ⟨r,U,_,e,a,b,f⟩
  exact (check_facts t c).mpr ⟨same_trans a (captured_start r),same_trans b (captured_end r),e ▸ f⟩

private theorem Bool_ext {a b : Bool} (e : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact False.elim (Bool.noConfusion (e.mpr rfl))
  · exact False.elim (Bool.noConfusion (e.mp rfl))
  rfl

theorem checker_alias {G : Value → Value → Prop} {p : Native} (t : Tree G p) {c d : Claim}
    (a : Same c.first d.first) (b : Same c.last d.last) (e : Same c.value d.value) :
    check t c=check t d := by
  apply Bool_ext
  refine (check_facts t c).trans ((Iff.intro ?_ ?_).trans (check_facts t d).symm)
  · rintro ⟨x,y,z⟩
    exact ⟨same_trans a.symm x,same_trans b.symm y,same_trans e.symm z⟩
  rintro ⟨x,y,z⟩
  exact ⟨same_trans a x,same_trans b y,same_trans e z⟩

theorem checker_regroup {G H : Value → Value → Prop} {p q : Native}
    (t : Tree G p) (u : Tree H q) (b : SameInterval p q) (e : leaves t=leaves u) (c : Claim) :
    check t c=check u c := by
  apply Bool_ext
  refine (check_facts t c).trans ((Iff.intro ?_ ?_).trans (check_facts u c).symm)
  · rintro ⟨x,y,z⟩
    exact ⟨same_trans x b.1,same_trans y b.2,LedgerNormalizedTree.group_independent t u e ▸ z⟩
  rintro ⟨x,y,z⟩
  exact ⟨same_trans x b.1.symm,same_trans y b.2.symm,(LedgerNormalizedTree.group_independent t u e).symm ▸ z⟩

#print axioms eq_iff
#print axioms check_facts
#print axioms physical_iff
#print axioms checker_alias
#print axioms checker_regroup
end LedgerTreeChecker
