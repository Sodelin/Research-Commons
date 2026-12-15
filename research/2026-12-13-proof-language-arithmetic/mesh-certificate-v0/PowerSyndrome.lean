import PowerSupport
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {ts rs : List (Claim n)}

def syndrome (ts : List (Claim n)) (bs : List Bool) := sumMask n (ts.map pack) bs

def Conflict (x y : Line) := x.bits=y.bits ∧ x.rhs≠y.rhs

private theorem joined {α : Type} (xs ys : List α) : (xs++ys).length=xs.length+ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add ..).symm

private theorem priced (xs ys : List Bool) : weight (xs++ys)=weight xs+weight ys := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    cases x with
    | false => exact ih
    | true => exact (congrArg Nat.succ ih).trans (Nat.succ_add ..).symm

private theorem xlen (a b : List Bool) (l : a.length=b.length) :
    (xorList a b).length=b.length := by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | contradiction
  | cons x xs ih =>
    cases b with
    | nil => contradiction
    | cons y ys => exact congrArg Nat.succ (ih ys (Nat.succ.inj l))

private theorem widthS (ts : List (Claim n)) (bs : List Bool) : (syndrome ts bs).bits.length=n := by
  have z (k) : (List.replicate k false).length=k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.length_cons,ih]
  induction ts generalizing bs with
  | nil => exact z n
  | cons x xs ih =>
    cases bs with
    | nil => exact z n
    | cons b bs =>
      cases b with
      | false => exact ih bs
      | true => exact (xlen _ _ ((line_size x).trans (ih bs).symm)).trans (ih bs)

private theorem assoc (x y z : Line) : plus (plus x y) z=plus x (plus y z) := by
  have bit (a b c : Bool) : Bool.xor (Bool.xor a b) c=Bool.xor a (Bool.xor b c) := by
    cases a <;> cases b <;> cases c <;> rfl
  have h (a b c : List Bool) : xorList (xorList a b) c=xorList a (xorList b c) := by
    induction a generalizing b c with
    | nil => rfl
    | cons a as' ih =>
      cases b with
      | nil => rfl
      | cons b bs =>
        cases c with
        | nil => rfl
        | cons c cs => rw [xorList,xorList,xorList,xorList,bit,ih]
  dsimp only [plus]
  rw [bit,h]

theorem syndrome_join (ts rs : List (Claim n)) (bs cs : List Bool) (l : bs.length=ts.length) :
    syndrome (ts++rs) (bs++cs)=plus (syndrome ts bs) (syndrome rs cs) := by
  induction ts generalizing bs with
  | nil =>
    cases bs with
    | cons _ _ => contradiction
    | nil =>
      have zero (xs : List Bool) : xorList (List.replicate xs.length false) xs=xs := by
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          rw [List.length_cons,List.replicate_succ,xorList,ih]
          cases x <;> rfl
      have v := zero (syndrome rs cs).bits
      rw [widthS] at v
      change syndrome rs cs=plus (blank n) (syndrome rs cs)
      dsimp only [plus,blank]
      rw [v]
      cases syndrome rs cs with
      | mk xs y => cases y <;> rfl
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      have e := ih bs (Nat.succ.inj l)
      cases b with
      | false => exact e
      | true => exact (congrArg (plus (pack x)) e).trans (assoc ..).symm

private theorem annihilate (a b : List Bool) (l : a.length=n) (r : b.length=n) :
    xorList a b=List.replicate n false ↔ a=b := by
  induction n generalizing a b with
  | zero => cases a <;> cases b <;> first | exact ⟨fun _=>rfl,fun _=>rfl⟩ | contradiction
  | succ n ih =>
    cases a with
    | nil => contradiction
    | cons x xs =>
      cases b with
      | nil => contradiction
      | cons y ys =>
        rw [xorList,List.replicate_succ]
        have t := ih xs ys (Nat.succ.inj l) (Nat.succ.inj r)
        constructor
        · intro h
          obtain ⟨p,q⟩ := List.cons.inj h
          rw [t.mp q]
          cases x <;> cases y <;> first | rfl | contradiction
        intro e
        obtain ⟨p,q⟩ := List.cons.inj e
        rw [t.mpr q,p]
        cases y <;> rfl

theorem conflict_check (ts rs : List (Claim n)) (bs cs : List Bool)
    (l : bs.length=ts.length) (r : cs.length=rs.length) :
    checkMask n ((ts++rs).map pack) (bs++cs)=true ↔ Conflict (syndrome ts bs) (syndrome rs cs) := by
  have len (xs : List (Claim n)) : (xs.map pack).length=xs.length := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih
  have test (a b : Bool) (p : Prop) [Decidable p] :
      (true && Bool.xor a b && decide p)=true ↔ p ∧ a≠b := by
    cases a <;> cases b <;>
      first | exact ⟨fun h=>False.elim (Bool.false_ne_true h),fun h=>False.elim (h.2 rfl)⟩
            | exact ⟨fun h=>⟨of_decide_eq_true h,by intro e;contradiction⟩,fun h=>decide_eq_true h.1⟩
  unfold checkMask
  rw [len,joined,joined,l,r,decide_eq_true rfl]
  have eq := syndrome_join ts rs bs cs l
  unfold syndrome at eq
  rw [eq]
  apply (test _ _ _).trans
  have e := annihilate _ _ (widthS ts bs) (widthS rs cs)
  exact ⟨fun h=>⟨e.mp h.1,h.2⟩,fun h=>⟨e.mpr h.1,h.2⟩⟩

private theorem cut (k m : Nat) (as' : List Bool) (l : as'.length=k+m) :
    ∃ bs cs,as'=bs++cs ∧ bs.length=k ∧ cs.length=m := by
  induction k generalizing as' with
  | zero => exact ⟨[],as',rfl,rfl,l.trans (Nat.zero_add _)⟩
  | succ k ih =>
    rw [Nat.succ_add] at l
    cases as' with
    | nil => contradiction
    | cons b xs =>
      obtain ⟨bs,cs,e,p,q⟩ := ih xs (Nat.succ.inj l)
      exact ⟨b::bs,cs,congrArg (List.cons b) e,congrArg Nat.succ p,q⟩

/-- Exact min-plus matching of local XOR syndromes, valid at arbitrary
    separator width. A zero mask allows a wholly local contradiction. -/
theorem syndrome_budget (ts rs : List (Claim n)) (k : Nat) :
    MaskBudget (ts++rs) k ↔ ∃ bs cs,bs.length=ts.length ∧ cs.length=rs.length ∧
      weight bs+weight cs≤k ∧ Conflict (syndrome ts bs) (syndrome rs cs) := by
  constructor
  · rintro ⟨zs,h,l⟩
    obtain ⟨bs,cs,e,p,q⟩ := cut _ _ zs ((clash_derived zs h).1.trans (joined ts rs))
    subst zs
    rw [priced] at l
    exact ⟨bs,cs,p,q,l,(conflict_check ts rs bs cs p q).mp h⟩
  rintro ⟨bs,cs,p,q,l,h⟩
  exact ⟨bs++cs,(conflict_check ts rs bs cs p q).mpr h,Nat.le_trans (Nat.le_of_eq (priced ..)) l⟩

theorem original_syndrome (b : Binary ts) (d : Binary rs) (k : Nat) :
    OriginalBudget (ts++rs) k ↔ ∃ bs cs,bs.length=ts.length ∧ cs.length=rs.length ∧
      weight bs+weight cs≤k ∧ Conflict (syndrome ts bs) (syndrome rs cs) :=
  (support_exact _ (fun a m=>((cat ..).mp m).elim (b a) (d a)) _).trans (syndrome_budget ..)

#print axioms syndrome_join
#print axioms conflict_check
#print axioms syndrome_budget
#print axioms original_syndrome
#eval (syndrome [ab,ac] [true,true],syndrome [bc] [true])
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once

