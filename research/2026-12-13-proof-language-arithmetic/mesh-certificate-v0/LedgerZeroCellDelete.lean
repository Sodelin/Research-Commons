import LedgerPartitionSupport
set_option autoImplicit false
namespace LedgerZeroCellDelete
open ModulusZone (Value)
open CoordinateStocks (Native score)
open AdjacentSplice (Same read Sat)
open ArbitraryTag (Table)
open LedgerPartitionSupport (vertex Covered)
open LedgerPaddingSupport (HasTag)
open OverlayGeometry (roll)
open SignedOrderCore PairArithmetic

def nextIndex (i j : Nat) := if j<i then j else j+1

private theorem index_early {i j : Nat} (h : j<i) : nextIndex i j=j := if_pos h
private theorem index_late {i j : Nat} (h : i≤j) : nextIndex i j=j+1 :=
  if_neg (Nat.not_lt_of_ge h)

private theorem index_valid {i j n : Nat} (h : j<n) : nextIndex i j<n+1 := by
  by_cases e : j<i
  · rw [index_early e]
    exact Nat.lt_trans h (Nat.lt_succ_self _)
  rw [index_late (Nat.le_of_not_gt e)]
  exact Nat.succ_lt_succ h

private theorem endpoint {p : Native} {i : Nat} (z : p.node i=p.node (i+1)) (j : Nat) :
    p.node (nextIndex i (j+1))=p.node (nextIndex i j+1) := by
  by_cases h : j<i
  · rw [index_early h]
    cases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with
    | inl e =>
      change j+1=i at e
      rw [e,index_late (Nat.le_refl i),←z]
    | inr e => rw [index_early e]
  have a := Nat.le_of_not_gt h
  rw [index_late a,index_late (Nat.le_trans a (Nat.le_succ j))]

/-- Discard exactly the selected position. Both spellings of the middle
    coordinate agree, so no retained width changes. -/
def drop (p : Native) (i n : Nat) (h : p.last=n+1) (z : p.node i=p.node (i+1)) : Native :=
  ⟨p.stock,p.stockPos,n,fun j=>p.node (nextIndex i j),fun j hj=>by
    have k : nextIndex i j<p.last := h.symm ▸ index_valid hj
    change p.node (nextIndex i j)≤p.node (nextIndex i (j+1))
    rw [endpoint z]
    exact p.ordered _ k⟩

def dropped {G : Value → Value → Prop} {p : Native} (A : Table G p)
    {i n : Nat} (h : p.last=n+1) (z : p.node i=p.node (i+1)) :
    Table G (drop p i n h z) where
  S := A.S
  pos := A.pos
  h := A.h
  val := fun j=>A.val (nextIndex i j)
  tag := fun j=>A.tag (nextIndex i j)
  inside := fun j hj=>by
    change p.node (nextIndex i j)≤A.tag (nextIndex i j) ∧
      A.tag (nextIndex i j)≤p.node (nextIndex i (j+1))
    rw [endpoint z]
    exact A.inside _ (h.symm ▸ index_valid hj)
  mesh := fun j hj=>by
    change p.node (nextIndex i (j+1))-p.node (nextIndex i j)≤A.h
    rw [endpoint z]
    exact A.mesh _ (h.symm ▸ index_valid hj)
  valid := fun j hj=>A.valid _ (h.symm ▸ index_valid hj)

private theorem roll_delete (f : Nat → Int) {i n : Nat} (h : i≤n) :
    roll (fun j=>f (nextIndex i j)) n + f i=roll f (n+1) := by
  induction n generalizing i with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h]
    rfl
  | succ n ih =>
    cases Nat.eq_or_lt_of_le h with
    | inl e =>
      subst i
      have p := WindowGeometry.eq (fun j=>f (nextIndex (n+1) j)) f (n+1)
        (fun j t=>congrArg f (index_early t))
      rw [p]
      rfl
    | inr q =>
      change (roll (fun j=>f (nextIndex i j)) n + f (nextIndex i n)) + f i=
        roll f (n+1)+f (n+1)
      rw [index_late (Nat.le_of_lt_succ q),asc,comm (f (n+1)),←asc,ih (Nat.le_of_lt_succ q)]

theorem score_preserved {G : Value → Value → Prop} {p : Native} (A : Table G p)
    {i n : Nat} (h : p.last=n+1) (z : p.node i=p.node (i+1)) (k : i≤n) :
    score (drop p i n h z) (dropped A h z).val=score p A.val := by
  let f := fun j=>(p.node (j+1)-p.node j)*A.val j
  have a : score (drop p i n h z) (dropped A h z).val=roll (fun j=>f (nextIndex i j)) n := by
    apply WindowGeometry.eq
    intro j _
    change (p.node (nextIndex i (j+1))-p.node (nextIndex i j))*A.val (nextIndex i j)=_
    rw [endpoint z]
  have zero : f i=0 := by dsimp only [f]; rw [←z,diag,zeroTimes]
  have e := roll_delete f k
  rw [zero,Int.add_zero] at e
  rw [a,e]
  change roll f (n+1)=roll f p.last
  rw [h]

theorem read_preserved {G : Value → Value → Prop} {p : Native} (A : Table G p)
    {i n : Nat} (h : p.last=n+1) (z : p.node i=p.node (i+1)) (k : i≤n) :
    read (dropped A h z)=read A := by
  have s := score_preserved A h z k
  change (⟨_,p.stock*A.S,_⟩ : Value)=⟨_,p.stock*A.S,_⟩
  congr 1

private theorem transfer_tag {G : Value → Value → Prop} {a b x y : Value}
    (p : Same a x) (q : Same b y) (h : HasTag G a b) : HasTag G x y := by
  obtain ⟨v,w,l,r,g⟩ := h
  exact ⟨v,w,GaugeReplay.carryLe p rfl l,GaugeReplay.carryLe rfl q r,g⟩

private theorem local_cell {p : Native} {i n : Nat} (h : p.last=n+1) (z : p.node i=p.node (i+1))
    (j : Nat) : Same (vertex (drop p i n h z) j) (vertex p (nextIndex i j)) ∧
    Same (vertex (drop p i n h z) (j+1)) (vertex p (nextIndex i j+1)) := by
  exact ⟨rfl,congrArg (fun x : Int=>x*p.stock) (endpoint z j)⟩

/-- Support for the zero-width cell is exactly the extra requirement
    to keep it in the literal partition, despite contributing zero. -/
theorem cover_iff {G : Value → Value → Prop} {p : Native} {i n : Nat}
    (h : p.last=n+1) (z : p.node i=p.node (i+1)) (k : i≤n) :
    Covered G p ↔ Covered G (drop p i n h z) ∧ HasTag G (vertex p i) (vertex p (i+1)) := by
  constructor
  · intro g
    refine ⟨?_,g i (h.symm ▸ Nat.lt_succ_of_le k)⟩
    intro j hj
    have e := local_cell h z j
    exact transfer_tag e.1.symm e.2.symm (g _ (h.symm ▸ index_valid hj))
  rintro ⟨g,tag⟩ j hj
  have jj : j<n+1 := h ▸ hj
  have back (m : Nat) (mn : m<n) (e : nextIndex i m=j) : HasTag G (vertex p j) (vertex p (j+1)) := by
    have f := local_cell h z m
    have r := transfer_tag f.1 f.2 (g m mn)
    rw [e] at r
    exact r
  cases Nat.lt_trichotomy j i with
  | inl e =>
    exact back j (Nat.lt_of_lt_of_le e k) (index_early e)
  | inr e =>
    cases e with
    | inl e => rw [e]; exact tag
    | inr e =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero i e)
      | succ m => exact back m (Nat.lt_of_succ_lt_succ jj) (index_late (Nat.le_of_lt_succ e))

#print axioms score_preserved
#print axioms read_preserved
#print axioms cover_iff
end LedgerZeroCellDelete
