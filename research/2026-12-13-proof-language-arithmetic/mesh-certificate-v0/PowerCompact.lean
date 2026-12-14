import PowerCutDP
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive
open SuffixPanel (flag seek)
open SuffixSharp (Ready)
open SuffixCount (count)
open VisibleSuffix (width)
variable {n m k : Nat}

def StrictRow (f : Fin m → Fin n) := ∀ i j, i.val<j.val → (f i).val < (f j).val
def Covers (f : Fin m → Fin n) (w : Weight n) :=
  ∀ x, 0 < w x → ∃ i,f i=x

theorem compares (f : Fin m → Fin n) (ord : StrictRow f) (i j : Fin m) :
    i.val≤j.val ↔ (f i).val≤(f j).val := by
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le h with e|l
    · rw [show i=j from Fin.ext e];exact Nat.le_refl _
    exact Nat.le_of_lt (ord i j l)
  exact fun h=>Nat.le_of_not_gt (fun e=>Nat.not_lt_of_ge h (ord j i e))

theorem lift_cut (f : Fin m → Fin n) (ord : StrictRow f) (q : Nat) :
    ∃ z, ∀ i,cut q i=cut z (f i) := by
  by_cases p : q<m
  · refine ⟨(f ⟨q,p⟩).val,?_⟩
    intro i
    have e := compares f ord ⟨q,p⟩ i
    unfold cut
    by_cases t : q≤i.val
    · exact (decide_eq_true t).trans (decide_eq_true (e.mp t)).symm
    exact (decide_eq_false t).trans (decide_eq_false (fun h=>t (e.mpr h))).symm
  refine ⟨n,?_⟩
  intro i
  exact (decide_eq_false (show ¬q≤i.val from fun g=>p (Nat.lt_of_le_of_lt g i.isLt))).trans
    (decide_eq_false (Nat.not_le_of_lt (f i).isLt)).symm

theorem extend_live (f : Fin m → Fin n) (ord : StrictRow f)
    (tree : Tree Nat m) (v : Weight m) (w : Weight n)
    (cover : Covers f w) (eq : ∀ i,v i=w (f i)) (win : Wins cut tree v) :
    Solves cut w (depth tree) := by
  induction tree generalizing v w with
  | leaf a =>
    change ∀ i,0<v i → i=a at win
    refine ⟨.leaf (f a),Nat.zero_le _,?_⟩
    intro x h
    obtain ⟨i,g⟩ := cover x h
    have e := win i (by rw [eq,g];exact h)
    exact g.symm.trans (congrArg f e)
  | ask q l r il ir =>
    obtain ⟨z,e⟩ := lift_cut f ord q
    have link (b) (i) : after v (cut q) b i=after w (cut z) b (f i) := by
      unfold after
      rw [e,eq]
    have sub (b) : Covers f (after w (cut z) b) := by
      intro x h
      apply cover x
      apply Nat.lt_of_lt_of_le h
      unfold after
      split
      · exact Nat.le_refl _
      exact Nat.sub_le _ _
    obtain ⟨u,a,x⟩ := il _ _ (sub false) (link false) win.1
    obtain ⟨b,c,y⟩ := ir _ _ (sub true) (link true) win.2
    refine ⟨.ask z u b,Nat.succ_le_succ ?_,x,y⟩
    change (if depth u ≤ depth b then depth b else depth u) ≤ max (depth l) (depth r)
    split
    · exact Nat.le_trans c (both ..).2
    exact Nat.le_trans a (both ..).1

theorem dead_true (w : Weight n) (empty : ∀ x,w x=0) (k) : testCuts k w=true := by
  have zero (u m) (l : m≤n) : stock (fun i=>sphere u (w i)) m l=0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [stock,ih,empty,sphere_zero]
  have h := decide_eq_true (show vol 0 w ≤ 1 from Nat.le_trans (Nat.le_of_eq (zero 0 n _)) (Nat.zero_le _))
  cases k with
  | zero => exact h
  | succ k =>
    rw [testCuts,if_pos (show vol (k+1) w ≤ cap (k+1)+1 from
      Nat.le_trans (Nat.le_of_eq (zero _ _ _)) (Nat.zero_le _)),h]
    rfl

theorem quotient_ok (w : Weight n) (f : Fin m → Fin n) (ord : StrictRow f)
    (cover : Covers f w) (k) :
    testCuts k w=true ↔ testCuts k (fun i=>w (f i))=true := by
  cases m with
  | zero =>
    have empty (x) : w x=0 := Nat.le_zero.mp (Nat.le_of_not_gt (fun h=>
      (cover x h).elim (fun i _=>nomatch i)))
    exact ⟨fun _=>dead_true (fun i : Fin 0=>w (f i)) (fun i=>nomatch i) k,fun _=>dead_true _ empty k⟩
  | succ m =>
    apply (test_ok (f ⟨0,Nat.succ_pos _⟩) k w).trans
    apply Iff.trans _ (test_ok ⟨0,Nat.succ_pos _⟩ _ _).symm
    constructor
    · rintro ⟨tree,g,h⟩
      have inj (a b) (e : f a=f b) : a=b := Fin.ext (Nat.le_antisymm
        ((compares f ord a b).mpr (Nat.le_of_eq (congrArg Fin.val e)))
        ((compares f ord b a).mpr (Nat.le_of_eq (congrArg Fin.val e.symm))))
      obtain ⟨u,t,z⟩ := restrict_solve cut f inj w tree h
      have represent (q : Nat) : ∃ y,∀ i, cut q (f i)=cut y i := by
        obtain ⟨y,_,e⟩ := first_threshold (fun i=>cut q (f i)) (fun i a l x=>
          decide_eq_true (Nat.le_trans (of_decide_eq_true x) ((compares f ord i a).mp l)))
        exact ⟨y,e⟩
      obtain ⟨v,b,o⟩ := win_transfer (fun q i=>cut q (f i)) cut represent u _ _
        (fun _=>rfl) z
      exact ⟨v,Nat.le_trans b (Nat.le_trans t g),o⟩
    rintro ⟨tr,le,g⟩
    obtain ⟨u,l,h⟩ := extend_live f ord tr _ w cover (fun _=>rfl) g
    exact ⟨u,Nat.le_trans l le,h⟩

#print axioms quotient_ok

structure Keep (w : Weight n) (m : Nat) where
  size : Nat
  row : Fin size → Fin n
  ord : StrictRow row
  below : ∀ i,(row i).val<m
  live : ∀ i,0<w (row i)
  full : ∀ x,x.val<m → 0<w x → ∃ i,row i=x

def pushLive {w : Weight n} (a : Keep w m) (h : m<n) (g : 0<w ⟨m,h⟩) :
    Keep w (m+1) :=
  let f (i : Fin (a.size+1)) := if l : i.val<a.size then a.row ⟨i.val,l⟩ else ⟨m,h⟩
  { size := a.size+1
    row := f
    ord := by
      intro i j l
      unfold f
      rw [dif_pos (Nat.lt_of_lt_of_le l (Nat.le_of_lt_succ j.isLt))]
      split
      · exact a.ord _ _ l
      exact a.below _
    below := by
      intro i
      unfold f
      split
      · exact Nat.lt_succ_of_lt (a.below _)
      exact Nat.lt_succ_self _
    live := by
      intro i
      unfold f
      split
      · exact a.live _
      exact g
    full := by
      intro x l p
      by_cases v : x.val<m
      · obtain ⟨i,e⟩ := a.full x v p
        refine ⟨⟨i.val,Nat.lt_succ_of_lt i.isLt⟩,?_⟩
        unfold f
        rw [dif_pos i.isLt]
        exact e
      refine ⟨⟨a.size,Nat.lt_succ_self _⟩,?_⟩
      unfold f
      rw [dif_neg (Nat.lt_irrefl _)]
      exact Fin.ext (Nat.le_antisymm (Nat.le_of_not_gt v) (Nat.le_of_lt_succ l)) }

def keep (w : Weight n) : (m : Nat) → m≤n → Keep w m
 | 0,_ => ⟨0,(fun i=>nomatch i),(fun i=>nomatch i),(fun i=>nomatch i),
     (fun i=>nomatch i),(fun _ l=>False.elim (Nat.not_lt_zero _ l))⟩
 | m+1,h =>
   let a := keep w m (Nat.le_of_lt h)
   if g : 0<w ⟨m,h⟩ then pushLive a h g else
     ⟨a.size,a.row,a.ord,(fun i=>Nat.lt_succ_of_lt (a.below i)),a.live,by
       intro x l p
       apply a.full x _ p
       apply Nat.lt_of_not_ge
       intro z
       have e : x=⟨m,h⟩ := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ l) z)
       exact g (e ▸ p)⟩

def support (w : Weight n) := keep w n (Nat.le_refl _)

def compact (w : Weight n) : Weight (support w).size :=
  fun i=>w ((support w).row i)

theorem compact_ok (w : Weight n) (k) :
    testCuts k w=true ↔ testCuts k (compact w)=true :=
  quotient_ok w (support w).row (support w).ord
    (fun x h=>(support w).full x x.isLt h) k

#print axioms keep
#print axioms compact_ok

theorem retarget (tree : Tree Nat n) (v w : Weight n)
    (same : ∀ i,v i=w i) (h : Wins cut tree v) : Wins cut tree w := by
  induction tree generalizing v w with
  | leaf a =>
    change ∀ i,0<v i → i=a at h
    exact fun i p=>h i (by rw [same];exact p)
  | ask q l r il ir =>
    have link (b) (i) : after v (cut q) b i=after w (cut q) b i := by
      unfold after
      rw [same]
    exact ⟨il _ _ (link false) h.1,ir _ _ (link true) h.2⟩

theorem proper_root (tree : Tree Nat n) (w : Weight n) (k)
    (win : Wins cut tree w) (d : depth tree≤k+1) (many : ¬vol 0 w ≤ 1) :
    ∃ i, i+1<n ∧ Solves cut (after w (cut (i+1)) false) k ∧
      Solves cut (after w (cut (i+1)) true) k := by
  induction tree with
  | leaf a => exact False.elim (many (sphere_bound cut (.leaf a) w win 0 (Nat.le_refl _)))
  | ask q l r il ir =>
    have e := Nat.le_of_succ_le_succ d
    have dl := Nat.le_trans (both _ _).1 e
    have dr := Nat.le_trans (both _ _).2 e
    cases q with
    | zero =>
      have h (i : Fin n) : after w (cut 0) true i=w i := if_pos (decide_eq_true (Nat.zero_le _))
      exact ir (retarget r _ w h win.2) (Nat.le_succ_of_le dr)
    | succ q =>
      by_cases a : q+1<n
      · exact ⟨q,a,⟨l,dl,win.1⟩,⟨r,dr,win.2⟩⟩
      have h (i : Fin n) : after w (cut (q+1)) false i=w i :=
        if_pos (decide_eq_false (fun g=>a (Nat.lt_of_le_of_lt g i.isLt)))
      exact il (retarget l _ w h win.1) (Nat.le_succ_of_le dl)

def proper (f : Nat → Bool) : Nat → Bool
 | 0 => false
 | 1 => false
 | m+2 => scan f m

theorem proper_ok (f : Nat → Bool) (n) :
    proper f n=true ↔ ∃ i,i+1<n ∧ f i=true := by
  cases n with
  | zero => exact ⟨(fun e=>nomatch e),fun h=>h.elim (fun _ x=>False.elim (Nat.not_lt_zero _ x.1))⟩
  | succ n =>
    cases n with
    | zero => exact ⟨(fun e=>nomatch e),fun h=>h.elim (fun _ x=>False.elim
        (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ x.1)))⟩
    | succ n =>
      apply (scan_spec f n).trans
      constructor
      · rintro ⟨i,l,q⟩
        exact ⟨i,Nat.succ_lt_succ (Nat.lt_succ_of_le l),q⟩
      rintro ⟨i,l,q⟩
      exact ⟨i,Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ l),q⟩

def fastCuts : Nat → {n : Nat} → Weight n → Bool
 | 0,_,w => decide (vol 0 w ≤ 1)
 | k+1,_,w =>
   let v := compact w
   if vol (k+1) v ≤ cap (k+1)+1 then
     decide (vol 0 v ≤ 1) || proper (fun i=>
       fastCuts k (after v (cut (i+1)) false) && fastCuts k (after v (cut (i+1)) true)) (support w).size
   else false

theorem fastCuts_ok (k) (w : Weight n) :
    fastCuts k w=true ↔ testCuts k w=true := by
  induction k generalizing n with
  | zero => exact Iff.rfl
  | succ k ih =>
    apply Iff.trans _ (compact_ok w (k+1)).symm
    rw [fastCuts]
    split
    next lim =>
      by_cases h : vol 0 (compact w) ≤ 1
      · rw [decide_eq_true h,testCuts,if_pos lim,decide_eq_true h];exact Iff.rfl
      rw [decide_eq_false h,Bool.false_or]
      have inh : ∃ x,0 < compact w x := by
        cases seek (fun x=>0 < compact w x) (fun _=>inferInstance) with
        | mk o g =>
          cases o with
          | some i => exact ⟨i,g.1⟩
          | none =>
            have z := dead_true (compact w) (fun i=>Nat.le_zero.mp (Nat.le_of_not_gt (g i i.isLt))) 0
            exact False.elim (h (of_decide_eq_true z))
      obtain ⟨a,_⟩ := inh
      apply (proper_ok ..).trans
      apply Iff.trans _ (test_ok a _ _).symm
      constructor
      · rintro ⟨i,_,p⟩
        obtain ⟨x,y⟩ := and_truth.mp p
        obtain ⟨l,lo,u⟩ := (test_ok a _ _).mp ((ih _).mp x)
        obtain ⟨r,hi,v⟩ := (test_ok a _ _).mp ((ih _).mp y)
        refine ⟨.ask (i+1) l r,Nat.succ_le_succ ?_,u,v⟩
        change (if depth l ≤ depth r then depth r else depth l) ≤ k
        split
        · exact hi
        exact lo
      rintro ⟨tree,d,g⟩
      obtain ⟨i,l,x,y⟩ := proper_root tree _ _ g d h
      exact ⟨i,l,and_truth.mpr ⟨(ih _).mpr ((test_ok a _ _).mpr x),
        (ih _).mpr ((test_ok a _ _).mpr y)⟩⟩
    next g => rw [testCuts,if_neg g]

#print axioms proper_root
#print axioms fastCuts_ok

theorem compact_physical {r d : Body} {j : Nat}
    (s : Ready r d j) (power : Body.app d=width r n) (w : Weight (count r d 0 j)) (k) :
    fastCuts k (fun i : Fin (n+1)=>w (ladder r d j i))=true ↔ Solves (flag s) w k :=
  (fastCuts_ok k _).trans (physical_dp s power w k)
#print axioms compact_physical

#eval let w : Weight 8 := fun i=>if i.val%2=0 then 0 else 2
      ((support w).size,fastCuts 4 w,fastCuts 5 w)

end FreeProofAction.PanelDesign.Adaptive

