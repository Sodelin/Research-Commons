import PowerCompact
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive
variable {n m k : Nat}

theorem diff_plus {a b : Nat} (ab : b ≤ a) : a - b + b = a := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    cases a with
    | zero => exact False.elim (Nat.not_succ_le_zero _ ab)
    | succ a => rw [Nat.succ_sub_succ_eq_sub]; exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ ab))

theorem reverse_total (i : Fin n) : (i.rev.val + i.val).succ = n :=
  diff_plus i.isLt

theorem reverse_order {i j : Fin n} (h : i.val≤j.val) : j.rev.val≤i.rev.val := by
  apply Nat.le_of_not_gt
  intro g
  have l := Nat.succ_lt_succ (Nat.add_lt_add_of_lt_of_le g h)
  rw [reverse_total,reverse_total] at l
  exact Nat.lt_irrefl _ l

theorem reverse_reverse (i : Fin n) : i.rev.rev=i := by
  have t := reverse_total i
  rw [Nat.add_comm] at t
  apply Fin.ext
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro g
    have l := Nat.succ_lt_succ (Nat.add_lt_add_of_lt_of_le g (Nat.le_refl i.rev.val))
    rw [t,reverse_total] at l
    exact Nat.lt_irrefl _ l
  apply Nat.le_of_not_gt
  intro g
  have l := Nat.succ_lt_succ (Nat.add_lt_add_of_lt_of_le g (Nat.le_refl i.rev.val))
  rw [t,reverse_total] at l
  exact Nat.lt_irrefl _ l

theorem reflect_cut (q : Nat) (n : Nat) : ∃ z,∀ i : Fin n, cut z i = !(cut q i.rev) := by
  obtain ⟨z,_,h⟩ := first_threshold (fun i : Fin n=> !(cut q i.rev)) (by
    intro i j l e
    change (!cut q i.rev)=true at e
    change (!cut q j.rev)=true
    by_cases d : q ≤ j.rev.val
    · rw [show cut q i.rev=true from decide_eq_true (Nat.le_trans d (reverse_order l))] at e
      contradiction
    rw [show cut q j.rev=false from decide_eq_false d];rfl)
  exact ⟨z,fun i=>(h i).symm⟩

#print axioms reverse_reverse
#print axioms reflect_cut

def flipRow (v : Weight n) : Weight n := fun i=>v i.rev

theorem reflect_tree (tree : Tree Nat n) (v : Weight n) (win : Wins cut tree v) :
    Solves cut (flipRow v) (depth tree) := by
  induction tree generalizing v with
  | leaf a =>
    refine ⟨.leaf a.rev,Nat.zero_le _,?_⟩
    intro i l
    exact (reverse_reverse i).symm.trans (congrArg Fin.rev (win i.rev l))
  | ask q l r il ir =>
    obtain ⟨z,e⟩ := reflect_cut q n
    have sub (b : Bool) (i : Fin n) :
        flipRow (after v (cut q) b) i = after (flipRow v) (cut z) (!b) i := by
      unfold flipRow after
      rw [e]
      cases b <;> cases cut q i.rev <;> rfl
    obtain ⟨x,g,a⟩ := ir _ win.2
    obtain ⟨y,h,b⟩ := il _ win.1
    refine ⟨.ask z x y,Nat.succ_le_succ ?_,retarget x _ _ (sub true) a,retarget y _ _ (sub false) b⟩
    change (if depth x≤depth y then depth y else depth x) ≤ max (depth l) (depth r)
    split
    · exact Nat.le_trans h (both ..).1
    exact Nat.le_trans g (both ..).2

theorem reverse_ok (k) (v : Weight n) :
    testCuts k v=true ↔ testCuts k (flipRow v)=true := by
  cases n with
  | zero => exact ⟨fun _=>dead_true _ (fun i : Fin 0=>nomatch i) k,fun _=>dead_true _ (fun i : Fin 0=>nomatch i) k⟩
  | succ n =>
    have a : Fin (n+1) := ⟨0,Nat.succ_pos _⟩
    apply (test_ok a k v).trans
    apply Iff.trans _ (test_ok a k _).symm
    constructor
    · rintro ⟨tr,g,h⟩
      obtain ⟨t,e,w⟩ := reflect_tree tr _ h
      exact ⟨t,Nat.le_trans e g,w⟩
    rintro ⟨tr,g,h⟩
    obtain ⟨t,e,w⟩ := reflect_tree tr _ h
    exact ⟨t,Nat.le_trans e g,retarget t _ v (fun i=>congrArg v (reverse_reverse i)) w⟩

theorem win_sub (t : Tree Nat n) (v w : Weight n) (h : ∀ i, v i ≤ w i) (win : Wins cut t w) :
    Wins cut t v := by
  induction t generalizing v w with
  | leaf a => exact fun i ok => win i (Nat.lt_of_lt_of_le ok (h i))
  | ask q l r il ir =>
    have sub (b : Bool) (i : Fin n) : after v (cut q) b i ≤ after w (cut q) b i := by
      unfold after
      split
      · exact h i
      exact Nat.sub_le_sub_right (h i) _
    exact ⟨il _ _ (sub false) win.1,ir _ _ (sub true) win.2⟩

#print axioms reverse_ok
#print axioms win_sub

/-- Deleting arbitrary labels and lowering survivors' credits cannot lose a win. -/
theorem subrow_win {v : Weight m} {w : Weight n} (f : Fin m → Fin n)
    (ord : StrictRow f) (le : ∀ i,v i ≤ w (f i)) {k k' : Nat} (kk : k ≤ k')
    (accept : testCuts k w=true) : testCuts k' v=true := by
  cases m with
  | zero => exact dead_true v (fun i : Fin 0=>nomatch i) k'
  | succ m =>
    let a : Fin (m+1) := ⟨0,Nat.succ_pos _⟩
    obtain ⟨tree,g,h⟩ := (test_ok (f a) k w).mp accept
    have inj (i j) (e : f i=f j) : i=j := Fin.ext (Nat.le_antisymm
      ((compares f ord i j).mpr (Nat.le_of_eq (congrArg Fin.val e)))
      ((compares f ord j i).mpr (Nat.le_of_eq (congrArg Fin.val e.symm))))
    obtain ⟨u,t,z⟩ := restrict_solve cut f inj w tree h
    have represent (q : Nat) : ∃ y,∀ i, cut q (f i)=cut y i := by
      obtain ⟨y,_,e⟩ := first_threshold (fun i=>cut q (f i)) (fun i b l x=>
        decide_eq_true (Nat.le_trans (of_decide_eq_true x) ((compares f ord i b).mp l)))
      exact ⟨y,e⟩
    obtain ⟨tr,b,o⟩ := win_transfer (fun q i=>cut q (f i)) cut represent u _ _
      (fun _=>rfl) z
    exact (test_ok a k' v).mpr ⟨tr,Nat.le_trans b (Nat.le_trans t (Nat.le_trans g kk)),win_sub tr v _ le o⟩

#print axioms subrow_win

def belowRow (v w : Weight n) : (m : Nat) → m≤n → Bool
  | 0,_ => true
  | m+1,h => decide (v ⟨m,h⟩ ≤ w ⟨m,h⟩) && belowRow v w m (Nat.le_of_lt h)

theorem below_ok (v w : Weight n) (m : Nat) (l : m≤n) (g : belowRow v w m l=true)
    (i : Fin n) (p : i.val<m) : v i ≤ w i := by
  induction m with
  | zero => exact False.elim (Nat.not_lt_zero _ p)
  | succ m ih =>
    obtain ⟨u,b⟩ := and_truth.mp g
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with e|h
    · rw [show i=⟨m,l⟩ from Fin.ext e]
      exact of_decide_eq_true u
    exact ih _ b h

def compareRow (v w : Weight n) : Bool :=
  if belowRow v w n (Nat.le_refl _) then true else belowRow v (flipRow w) n (Nat.le_refl _)

theorem compare_ok (v w : Weight n) (c : compareRow v w=true) {a b : Nat}
    (ab : a ≤ b) (s : testCuts a w=true) : testCuts b v=true := by
  unfold compareRow at c
  split at c
  next h => exact subrow_win (fun i=>i) (fun _ _ l=>l) (fun i=>below_ok _ _ _ _ h i i.isLt) ab s
  exact subrow_win (fun i=>i) (fun _ _ l=>l)
    (fun i=>below_ok _ _ _ _ c i i.isLt) ab ((reverse_ok ..).mp s)

structure Entry (n : Nat) where
  credit : Weight n
  limit : Nat
  answer : Bool
  valid : answer=true ↔ testCuts limit credit=true

def saveRow (k : Nat) (w : Weight n) : Entry n :=
  ⟨w,k,fastCuts k w,fastCuts_ok k w⟩

def lookup (k : Nat) (v : Weight n) (e : Entry n) : Option Bool :=
  if e.answer then
    if e.limit ≤ k then if compareRow v e.credit then some true else none else none
  else
    if k ≤ e.limit then if compareRow e.credit v then some false else none else none

theorem lookup_ok (k) (v : Weight n) (e : Entry n) (b : Bool)
    (hit : lookup k v e=some b) : b=true ↔ testCuts k v=true := by
  unfold lookup at hit
  split at hit
  next y =>
    split at hit
    next g =>
      split at hit
      next c =>
        cases hit
        exact ⟨fun _=>compare_ok _ _ c g (e.valid.mp y),fun _=>rfl⟩
      contradiction
    contradiction
  next no =>
    split at hit
    next g =>
      split at hit
      next c =>
        cases hit
        exact ⟨(fun h=>nomatch h),fun h=>False.elim (no (e.valid.mpr (compare_ok _ _ c g h)))⟩
      contradiction
    contradiction

#print axioms lookup_ok

def cached (k : Nat) (v : Weight n) : List (Entry n) → Bool
  | [] => fastCuts k v
  | e :: es => match lookup k v e with
    | some answer => answer
    | none => cached k v es

theorem cached_ok (k) (v : Weight n) (es : List (Entry n)) :
    cached k v es=true ↔ testCuts k v=true := by
  induction es with
  | nil => exact fastCuts_ok k v
  | cons e es ih =>
    rw [cached]
    cases eq : lookup k v e with
    | none => exact ih
    | some b => exact lookup_ok k v e b eq

open SuffixPanel (flag)
open SuffixSharp (Ready)
open SuffixCount (count)
open VisibleSuffix (width)

theorem cached_physical {r d : Body} {j : Nat}
    (s : Ready r d j) (power : Body.app d=width r n) (w : Weight (count r d 0 j)) (k)
    (es : List (Entry (support (fun i : Fin (n+1)=>w (ladder r d j i))).size)) :
    cached k (compact (fun i : Fin (n+1)=>w (ladder r d j i))) es=true ↔ Solves (flag s) w k :=
  (cached_ok ..).trans ((compact_ok _ k).symm.trans (physical_dp s power w k))

#print axioms cached_physical
#eval let v : Weight 3 := fun i=>if i.val=0 then 2 else 1
      let w : Weight 3 := fun i=>if i.val=2 then 2 else 1
      (lookup 7 w (saveRow 5 v),lookup 0 w (saveRow 1 v),lookup 2 w (saveRow 5 v))
end FreeProofAction.PanelDesign.Adaptive
