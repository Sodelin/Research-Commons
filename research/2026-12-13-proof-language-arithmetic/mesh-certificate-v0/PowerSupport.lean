import PowerOptimal
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
variable {n : Nat} {ts rs : List (Claim n)}

def weight : List Bool → Nat
  | [] => 0
  | false::bs => weight bs
  | true::bs => weight bs+1

private theorem fitsLen (bs : List Bool) : weight bs≤bs.length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    cases b with
    | false => exact Nat.le_succ_of_le ih
    | true => exact Nat.succ_le_succ ih

private theorem mappedLength (us : List (Claim n)) : (us.map pack).length=us.length := by
  induction us with
  | nil => rfl
  | cons _ _ h => exact congrArg Nat.succ h

private theorem subBin (p : rs.Sublist ts) (b : Binary ts) : Binary rs := by
  induction p with
  | slnil => exact b
  | cons _ _ ih => exact ih (fun x h=>b x (.tail _ h))
  | cons₂ _ _ ih =>
    intro x m
    cases m with
    | head => exact b _ (.head _)
    | tail _ h => exact ih (fun y k=>b y (.tail _ k)) x h

theorem extend (p : rs.Sublist ts) (bs : List Bool) (e : bs.length=rs.length) :
    ∃ cs : List Bool,cs.length=ts.length ∧ weight cs=weight bs ∧
      sumMask n (ts.map pack) cs=sumMask n (rs.map pack) bs := by
  induction p generalizing bs with
  | slnil => exact ⟨bs,e,rfl,rfl⟩
  | cons a _ ih =>
    obtain ⟨cs,l,r,h⟩ := ih bs e
    exact ⟨false::cs,congrArg Nat.succ l,r,h⟩
  | cons₂ a _ ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨cs,l,r,h⟩ := ih bs (Nat.succ.inj e)
      cases b with
      | false => exact ⟨false::cs,congrArg Nat.succ l,r,h⟩
      | true => exact ⟨true::cs,congrArg Nat.succ l,congrArg Nat.succ r,congrArg (plus (pack a)) h⟩

theorem restrict (ts : List (Claim n)) (bs : List Bool) (e : bs.length=ts.length) :
    ∃ rs : List (Claim n),rs.Sublist ts ∧ rs.length=weight bs ∧
      sumMask n (rs.map pack) (List.replicate rs.length true)=sumMask n (ts.map pack) bs := by
  induction ts generalizing bs with
  | nil =>
    cases bs with
    | nil => exact ⟨[],.slnil,rfl,rfl⟩
    | cons _ _ => contradiction
  | cons a ts ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨rs,p,v,h⟩ := ih bs (Nat.succ.inj e)
      cases b with
      | false => exact ⟨rs,.cons a p,v,h⟩
      | true =>
        refine ⟨a::rs,.cons₂ a p,congrArg Nat.succ v,?_⟩
        rw [List.length_cons,List.replicate_succ]
        exact congrArg (plus (pack a)) h

private theorem retest (xs ys : List (Claim n)) (bs cs : List Bool)
    (h : checkMask n (xs.map pack) bs=true) (l : cs.length=ys.length)
    (e : sumMask n (ys.map pack) cs=sumMask n (xs.map pack) bs) :
    checkMask n (ys.map pack) cs=true := by
  have p := mask_length _ _ h
  unfold checkMask at *
  rw [e,mappedLength,l,decide_eq_true rfl]
  rw [p,decide_eq_true rfl] at h
  exact h

def OriginalBudget (ts : List (Claim n)) (k : Nat) :=
  ∃ rs : List (Claim n),rs.Sublist ts ∧ rs.length≤k ∧ ∀ f,¬Fits rs f

def MaskBudget (ts : List (Claim n)) (k : Nat) :=
  ∃ bs,checkMask n (ts.map pack) bs=true ∧ weight bs≤k

theorem support_exact (ts : List (Claim n)) (b : Binary ts) (k : Nat) :
    OriginalBudget ts k ↔ MaskBudget ts k := by
  constructor
  · rintro ⟨rs,p,l,no⟩
    obtain ⟨bs,h⟩ := (iff_mask rs (subBin p b)).mp no
    have q := (mask_length _ _ h).trans (mappedLength rs)
    obtain ⟨cs,r,v,e⟩ := extend p bs q
    refine ⟨cs,retest _ _ _ _ h r e,?_⟩
    rw [v]
    apply Nat.le_trans (fitsLen bs)
    rw [q]
    exact l
  rintro ⟨bs,h,l⟩
  obtain ⟨rs,p,v,e⟩ := restrict ts bs ((mask_length _ _ h).trans (mappedLength ts))
  have q (j : Nat) : (List.replicate j true).length=j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ,List.length_cons,ih]
  exact ⟨rs,p,Nat.le_trans (Nat.le_of_eq v) l,check_sound _ (subBin p b) _ (retest _ _ _ _ h (q _) e)⟩
#print axioms extend
#print axioms restrict
#print axioms support_exact

theorem positive_support (ts : List (Claim n)) (b : Binary ts) : ¬MaskBudget ts 0 := by
  intro h
  obtain ⟨rs,_,l,t⟩ := (support_exact ts b 0).mpr h
  cases rs with
  | nil => exact t (fun _=>false) (fun _ m=>nomatch m)
  | cons _ _ => exact Nat.not_succ_le_zero _ l

theorem Trace.order (p : Trace ts rs) : rs.Sublist ts := by
  induction p with
  | start => exact .slnil
  | keep _ _ _ _ ih => exact .cons₂ _ ih
  | drop _ _ _ ih => exact .cons _ ih

/-- Conflict needs at most one more original equation than physical bits:
    keep the first row breaking feasibility and an independent basis of its tail. -/
theorem small_core (ts : List (Claim n)) (b : Binary ts) (bad : ∀ f,¬Fits ts f) :
    OriginalBudget ts (n+1) := by
  induction ts with
  | nil => exact False.elim (bad (fun _=>false) (fun _ m=>nomatch m))
  | cons a ts ih =>
    have c : Binary ts := fun _ m=>b _ (.tail _ m)
    cases compress ts c with
    | infeasible bs h =>
      obtain ⟨rs,p,l,t⟩ := ih c (check_sound ts c bs h)
      exact ⟨rs,.cons a p,l,t⟩
    | feasible z ok rs p =>
      refine ⟨a::rs,.cons₂ a p.order,Nat.succ_le_succ (p.independent c z ok).bound,?_⟩
      intro f g
      apply bad f
      intro u m
      cases m with
      | head => exact g _ (.head _)
      | tail _ h => exact (p.equiv c f).mpr (fun _ k=>g _ (.tail _ k)) u h

theorem bounded_mask (ts : List (Claim n)) (b : Binary ts) :
    (∀ f,¬Fits ts f) ↔ MaskBudget ts (n+1) := by
  constructor
  · exact fun h=>(support_exact ts b _).mp (small_core ts b h)
  rintro ⟨bs,h,_⟩
  exact check_sound ts b _ h

#print axioms positive_support
#print axioms Trace.order
#print axioms small_core
#print axioms bounded_mask

def foldRow : List (Claim n) → Claim n
  | [] => pair .blank .blank 0
  | a::us => combine a (foldRow us)

private theorem every (ts : List (Claim n)) : ProofOf ts (foldRow ts) (List.replicate ts.length true) := by
  induction ts with
  | nil =>
    have h (k) (l : k≤n) : tab (coeff (pair .blank .blank 0)) k l=List.replicate k false := by
      induction k with
      | zero => rfl
      | succ k ih => rw [List.replicate_succ,tab,ih];rfl
    refine ⟨rfl,?_⟩
    rw [foldRow,pack,h]
    rfl
  | cons a ts ih =>
    unfold ProofOf
    rw [List.length_cons,List.replicate_succ,foldRow,combine_ok]
    exact ⟨congrArg Nat.succ ih.1,congrArg (plus (pack a)) ih.2⟩

def deny (ts : List (Claim n)) := opposite (foldRow ts)::ts

private theorem denyBin (b : Binary ts) : Binary (deny ts) := by
  have d : (foldRow ts).row.d=2 := by
    cases ts with
    | nil => rfl
    | cons a xs => exact b a (.head _)
  intro t m
  cases m with
  | head => exact d
  | tail _ h => exact b _ h

theorem all_needed (b : Binary ts) (ind : Independent ts) (z : Row n) (ok : Fits ts z) (k : Nat) :
    OriginalBudget (deny ts) k ↔ ts.length+1≤k := by
  constructor
  · intro p
    obtain ⟨bs,h,l⟩ := (support_exact _ (denyBin b) k).mp p
    have v := (mask_length _ _ h).trans (mappedLength _)
    cases bs with
    | nil => contradiction
    | cons c cs =>
      have u := Nat.succ.inj (show cs.length+1=ts.length+1 from v)
      cases c with
      | false =>
        exact False.elim (check_sound ts b cs (retest _ _ _ cs h u rfl) z ok)
      | true =>
        have q := peel ts (foldRow ts) cs h
        have e := ind.unique cs _ u (every ts).1 (congrArg Line.bits (q.2.trans (every ts).2.symm))
        have w (j : Nat) : weight (List.replicate j true)=j := by
          induction j with
          | zero => rfl
          | succ j ih => rw [List.replicate_succ,weight,ih]
        rw [weight,e,w] at l
        exact l
  intro l
  have d : (foldRow ts).row.d=2 := denyBin b (opposite (foldRow ts)) (.head _)
  exact ⟨deny ts,List.Sublist.refl _,l,(augmented ts _ d).mp (proof_sound ts _ b d _ (every ts))⟩
#print axioms all_needed

def pin (i : Fin n) : Claim n := pair (.tap i 1) .blank 0
def pins (n : Nat) : (k : Nat) → k≤n → List (Claim n)
  | 0,_ => []
  | k+1,l => pin ⟨k,l⟩::pins n k (Nat.le_of_lt l)

private theorem pin_ok (i : Fin n) (f : Row n) : Holds (pin i) f ↔ f i=false := by
  change Same 2 ((if f i then 1 else 0)+0) (0+0) ↔ _
  cases f i with
  | false => exact ⟨fun _=>rfl,fun _=>⟨0,by decide,0,0,rfl,rfl⟩⟩
  | true =>
    exact ⟨fun h=>False.elim (Bool.false_ne_true ((check_ok 2 1).mpr ((same_ok (by decide : 0<2) 1 0).mp h))),
      fun h=>False.elim (Bool.false_ne_true h.symm)⟩

private theorem pins_ok (n k : Nat) (l : k≤n) :
    Binary (pins n k l) ∧ (pins n k l).length=k ∧
    (∀ f : Row n,(∀ i : Fin n,i.val<k → f i=false) → Fits (pins n k l) f) ∧
    Nonempty (Trace (pins n k l) (pins n k l)) := by
  induction k with
  | zero => exact ⟨fun _ m=>(nomatch m),rfl,fun _ _ _ m=>(nomatch m),⟨.start⟩⟩
  | succ k ih =>
    obtain ⟨b,u,g,⟨t⟩⟩ := ih (Nat.le_of_lt l)
    rw [pins]
    refine ⟨?_,congrArg Nat.succ u,?_,?_⟩
    · intro a m
      cases m with
      | head => rfl
      | tail _ h => exact b _ h
    · intro f r a m
      cases m with
      | head => exact (pin_ok _ _).mpr (r _ (Nat.lt_succ_self k))
      | tail _ h => exact g f (fun i v=>r i (Nat.lt_succ_of_lt v)) a h
    let f : Row n := fun i=>decide (i.val=k)
    refine ⟨.keep t f (g f ?_) ?_⟩
    · exact fun i v=>decide_eq_false (Nat.ne_of_lt v)
    intro m
    have e := (pin_ok _ _).mp m
    exact Bool.false_ne_true (e.symm.trans (decide_eq_true rfl))

def tightCore (n : Nat) := deny (pins n n (Nat.le_refl _))

theorem sharp_core (n k : Nat) : OriginalBudget (tightCore n) k ↔ n+1≤k := by
  obtain ⟨b,l,g,⟨p⟩⟩ := pins_ok n n (Nat.le_refl _)
  have ok := g (fun _=>false) (fun _ _=>rfl)
  have h := all_needed b (p.independent b _ ok) _ ok k
  rw [l] at h
  exact h

#print axioms sharp_core
#eval [0,1,4,10].map (fun n=>checkMask n ((tightCore n).map pack) (List.replicate (n+1) true))
#eval [[true,false,true],[false,true,true],[true,true,false]].map
  (checkMask 0 ([clash 0,clash 0,pair .blank .blank 0].map pack))
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos.Modular.Affine.Parity.Packed.Once
