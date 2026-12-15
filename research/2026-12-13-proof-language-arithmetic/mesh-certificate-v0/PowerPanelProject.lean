import PowerPanelRank
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel
variable {n m : Nat}

private def sumRows (f g : Row n) : Row n := fun i=>Bool.xor (f i) (g i)

private theorem sumBits (t : Claim n) (f g : Row n) :
    linearPart t (sumRows f g)=Bool.xor (linearPart t f) (linearPart t g) := by
  have aux (k : Nat) (h : k≤n) (bs : List Bool) :
      dot (sumRows f g) k h bs=Bool.xor (dot f k h bs) (dot g k h bs) := by
    induction k generalizing bs with
    | zero => rfl
    | succ k ih =>
      cases bs with
      | nil => rfl
      | cons a bs =>
        rw [dot,dot,dot,ih]
        unfold sumRows
        cases dot f k (Nat.le_of_lt h) bs <;> cases dot g k (Nat.le_of_lt h) bs <;>
          cases f ⟨k,h⟩ <;> cases g ⟨k,h⟩ <;> cases a <;> rfl
  exact aux _ _ _


private theorem same_bit (x y : Nat) : Same 2 x y ↔ parity x=parity y := by
  apply (same_ok (by decide) ..).trans
  change 2 ∣ x+1*y ↔ _
  rw [Nat.one_mul]
  have h : 2 ∣ x+y ↔ parity (x+y)=false := by
    apply (check_ok ..).symm.trans
    unfold parity
    cases check 2 (x+y)
    · exact ⟨fun t=>by contradiction,fun t=>by contradiction⟩
    exact ⟨fun _=>rfl,fun _=>rfl⟩
  apply h.trans
  rw [add_bit]
  cases parity x <;> cases parity y <;> first | exact ⟨fun _=>rfl,fun _=>rfl⟩ | exact ⟨fun t=>by contradiction,fun t=>by contradiction⟩

private theorem null (t : Claim n) : linearPart t (fun _=>false)=false := by
  have aux (k : Nat) (l : k≤n) (bs : List Bool) : dot (fun _=>false) k l bs=false := by
    induction k generalizing bs with
    | zero => rfl
    | succ k ih => cases bs with
      | nil => rfl
      | cons a bs => rw [dot,ih];rfl
  exact aux _ _ _

variable (p : Fin m → Claim n) (a : Basis p m)

def column (j : Fin a.rank) := a.lift (fun i=>decide (i.val=j.val))

private def synth (z : Row a.rank) : (k : Nat) → k≤a.rank → Row n
  | 0,_ => fun _=>false
  | k+1,h =>
    let f := synth z k (Nat.le_of_lt h)
    if z ⟨k,h⟩ then sumRows f (column p a ⟨k,h⟩) else f

def sectionRow (z : Row a.rank) := synth p a z a.rank (Nat.le_refl _)

theorem section_ok (z : Row a.rank) (i : Fin a.rank) : encode p a (sectionRow p a z) i=z i := by
  have aux (k) (h : k≤a.rank) :
      linearPart (p (a.idx i)) (synth p a z k h)=(if i.val<k then z i else false) := by
    induction k with
    | zero => rw [if_neg (Nat.not_lt_zero _),synth,null]
    | succ k ih =>
      rw [synth]
      have col : linearPart (p (a.idx i)) (column p a ⟨k,h⟩)=decide (i.val=k) :=
        a.onto (fun j=>decide (j.val=k)) i
      by_cases e : i.val=k
      · obtain ⟨i,v⟩ := i
        change i=k at e
        subst i
        split
        · next u =>
          rw [sumBits,ih,col,decide_eq_true rfl,if_neg (Nat.lt_irrefl k),
            if_pos (Nat.lt_succ_self k),u]
          rfl
        next u =>
          rw [ih,if_neg (Nat.lt_irrefl k),if_pos (Nat.lt_succ_self k)]
          cases w : z ⟨k,v⟩
          · rfl
          exact False.elim (u w)
      have eq : (if i.val<k then z i else false)=(if i.val<k+1 then z i else false) := by
        split
        · next q => rw [if_pos (Nat.lt_succ_of_lt q)]
        next q =>
          rw [if_neg (fun w=>q ((Nat.lt_or_eq_of_le (Nat.le_of_lt_succ w)).resolve_right e))]
      split
      · rw [sumBits,ih,col,decide_eq_false e,eq]
        cases (if i.val<k+1 then z i else false) <;> rfl
      exact (ih _).trans eq
  exact (aux _ (Nat.le_refl _)).trans (if_pos i.isLt)

private def wiring (t : Claim n) : (k : Nat) → k≤a.rank → Wiring a.rank
  | 0,_ => .blank
  | k+1,h => .merge (wiring t k (Nat.le_of_lt h))
      (.tap ⟨k,h⟩ (if linearPart t (column p a ⟨k,h⟩) then 1 else 0))

def projectClaim (t : Claim n) : Claim a.rank :=
  pair (wiring p a t a.rank (Nat.le_refl _)) .blank (if (pack t).rhs then 1 else 0)

theorem project_holds (t : Claim n) (d : t.row.d=2) (z : Row a.rank) :
    Holds (projectClaim p a t) z ↔ Holds t (sectionRow p a z) := by
  have w (k) (h : k≤a.rank) :
      parity (value z (wiring p a t k h))=linearPart t (synth p a z k h) := by
    induction k with
    | zero => rw [synth,null];rfl
    | succ k ih =>
      rw [wiring,value,value,add_bit,ih,synth]
      split
      · rw [sumBits]
        cases linearPart t (column p a ⟨k,h⟩) <;> rfl
      cases linearPart t (synth p a z k (Nat.le_of_lt h)) <;> rfl
  apply Iff.trans _ (pack_ok t d _)
  change Same 2 (value z (wiring p a t a.rank (Nat.le_refl _))+0)
    (0+(if (pack t).rhs then 1 else 0)) ↔ linearPart t (sectionRow p a z)=(pack t).rhs
  apply (same_bit ..).trans
  rw [Nat.zero_add,Nat.add_zero,w]
  cases (pack t).rhs <;> exact Iff.rfl

theorem project_fit (b : BinaryPanel p) (xs : List (Claim n)) (bin : Binary xs)
    (reads : Reads p xs) :
    (∃ f,Fits xs f) ↔ ∃ z,Fits (xs.map (projectClaim p a)) z := by
  constructor
  · rintro ⟨f,h⟩
    refine ⟨encode p a f,?_⟩
    intro t m
    obtain ⟨x,u,rfl⟩ := (mapped ..).mp m
    apply (project_holds p a x (bin _ u) _).mpr
    exact reads x u f _ ((agreement p b a _ _).mp
      (fun i=>(section_ok p a _ i).symm)) (h x u)
  rintro ⟨z,h⟩
  exact ⟨sectionRow p a z,fun t m=>(project_holds p a t (bin t m) z).mp
    (h _ ((mapped ..).mpr ⟨t,m,rfl⟩))⟩

private theorem mapPick (xs : List (Claim n)) (bs : List Bool) :
    (picked xs bs).map (projectClaim p a)=picked (xs.map (projectClaim p a)) bs := by
  induction xs generalizing bs with
  | nil => rfl
  | cons x xs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      cases b with
      | false => exact ih bs
      | true => exact congrArg (List.cons _) (ih bs)

private theorem subPick (xs : List (Claim n)) (bs : List Bool) : (picked xs bs).Sublist xs := by
  induction xs generalizing bs with
  | nil => exact .slnil
  | cons x xs ih =>
    cases bs with
    | nil => exact List.nil_sublist _
    | cons b bs =>
      cases b with
      | false => exact .cons _ (ih bs)
      | true => exact .cons₂ _ (ih bs)

theorem selected_bad (b : BinaryPanel p) (xs : List (Claim n)) (bin : Binary xs)
    (reads : Reads p xs) (bs : List Bool) :
    (∀ f,¬Fits (picked xs bs) f) ↔ ∀ z,¬Fits (picked (xs.map (projectClaim p a)) bs) z := by
  rw [←mapPick]
  have s := subPick xs bs
  have h := project_fit p a b (picked xs bs) (fun t m=>bin t (s.subset m))
    (fun t m=>reads t (s.subset m))
  constructor
  · intro no z q
    obtain ⟨f,w⟩ := h.mpr ⟨z,q⟩
    exact no _ w
  intro no f q
  obtain ⟨z,w⟩ := h.mp ⟨f,q⟩
  exact no _ w

private theorem push {xs ys : List (Claim n)} (s : ys.Sublist xs) :
    (ys.map (projectClaim p a)).Sublist (xs.map (projectClaim p a)) ∧
    (ys.map (projectClaim p a)).length=ys.length := by
  induction s with
  | slnil => exact ⟨.slnil,rfl⟩
  | cons _ _ ih => exact ⟨.cons _ ih.1,ih.2⟩
  | cons₂ _ _ ih => exact ⟨.cons₂ _ ih.1,congrArg Nat.succ ih.2⟩

private theorem pull (xs : List (Claim n)) (zs : List (Claim a.rank))
    (s : zs.Sublist (xs.map (projectClaim p a))) :
    ∃ ys : List (Claim n),ys.Sublist xs ∧ ys.map (projectClaim p a)=zs := by
  induction xs generalizing zs with
  | nil => rw [List.map_nil] at s;cases s;exact ⟨[],.slnil,rfl⟩
  | cons x xs ih =>
    rw [List.map_cons] at s
    cases s with
    | cons _ r =>
      obtain ⟨ys,h,e⟩ := ih _ r
      exact ⟨ys,.cons _ h,e⟩
    | cons₂ _ r =>
      obtain ⟨ys,h,e⟩ := ih _ r
      exact ⟨x::ys,.cons₂ _ h,congrArg (List.cons _) e⟩

theorem project_budget (b : BinaryPanel p) (xs : List (Claim n)) (bin : Binary xs)
    (reads : Reads p xs) (k : Nat) :
    OriginalBudget xs k ↔ OriginalBudget (xs.map (projectClaim p a)) k := by
  have h (ys) (s : List.Sublist ys xs) := project_fit p a b ys (fun t u=>bin t (s.subset u))
    (fun t u=>reads t (s.subset u))
  constructor
  · rintro ⟨ys,s,l,no⟩
    obtain ⟨v,w⟩ := push p a s
    refine ⟨_,v,w.symm ▸ l,?_⟩
    intro z fit
    obtain ⟨f,q⟩ := (h ys s).mpr ⟨z,fit⟩
    exact no _ q
  rintro ⟨zs,s,l,no⟩
  obtain ⟨ys,r,rfl⟩ := pull p a xs zs s
  rw [(push p a r).2] at l
  refine ⟨_,r,l,?_⟩
  intro f fit
  obtain ⟨z,q⟩ := (h ys r).mp ⟨f,fit⟩
  exact no _ q

#print axioms project_budget
private def sample := basis examplePanel (by intro i;unfold examplePanel;split <;> rfl) 2 (Nat.le_refl _)
#eval sample.rank
#eval lookupS ([ab,bc,ac].map (projectClaim examplePanel sample)) (pack (clash sample.rank))
#print axioms project_fit
#print axioms selected_bad
#print axioms section_ok
#print axioms project_holds
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once.Sparse.ProbePanel

