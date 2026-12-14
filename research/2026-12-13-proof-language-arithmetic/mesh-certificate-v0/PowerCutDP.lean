import PowerFlank
import PowerRobust
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive
open SuffixPanel (flag passes seek)
open SuffixSharp (Ready)
open SuffixCount (count)
open SuffixRelabel (Label reads)
open RadixPhase (Letter)
open PowerPanel (zeros hit)
open VisibleSuffix (width)
variable {n k m : Nat} {Q : Type} (read : Q → Fin n → Bool)

def cut (j : Nat) (i : Fin n) := decide (j≤i.val)

def scan (f : Nat → Bool) : Nat → Bool
 | 0 => f 0
 | u+1 => f (u+1) || scan f u

def testCuts : Nat → Weight n → Bool
 | 0,w => decide (vol 0 w ≤ 1)
 | k+1,w =>
   if vol (k+1) w ≤ cap (k+1)+1 then
     decide (vol 0 w ≤ 1) || scan (fun j=>
       testCuts k (after w (cut j) false) && testCuts k (after w (cut j) true)) n
   else false


theorem scan_spec (f : Nat → Bool) (m) :
    scan f m=true ↔ ∃ j,j≤m ∧ f j=true := by
  induction m with
  | zero =>
    constructor
    · exact fun h=>⟨0,Nat.le_refl _,h⟩
    rintro ⟨j,l,h⟩
    rw [Nat.le_zero.mp l] at h
    exact h
  | succ m ih =>
    rw [scan]
    constructor
    · intro h
      cases e : f (m+1) with
      | true => exact ⟨m+1,Nat.le_refl _,e⟩
      | false =>
        rw [e] at h
        obtain ⟨j,l,z⟩ := ih.mp h
        exact ⟨j,Nat.le_succ_of_le l,z⟩
    rintro ⟨j,l,h⟩
    cases e : f (m+1) with
    | true => rfl
    | false =>
      exact ih.mpr ⟨j,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne l
        (fun g=>Bool.false_ne_true (e.symm.trans ((congrArg f g).symm.trans h)))),h⟩

theorem first_threshold (f : Fin n → Bool)
    (mono : ∀ i u : Fin n, i.val≤u.val → f i=true → f u=true) :
    ∃ j,j≤n ∧ ∀ i,f i=cut j i := by
  have aux (m) (lim : m≤n) : (∀ i : Fin n,i.val<m → f i=false) ∨
      ∃ j,j≤n ∧ ∀ i,f i=cut j i := by
    induction m with
    | zero => exact .inl (fun _ h=>False.elim (Nat.not_lt_zero _ h))
    | succ m ih =>
      rcases ih (Nat.le_of_lt lim) with z|g
      · let x : Fin n := ⟨m,lim⟩
        cases h : f x with
        | false =>
          left
          intro i e
          by_cases p : i.val<m
          · exact z i p
          have eq : i=x := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ e) (Nat.le_of_not_gt p))
          exact eq ▸ h
        | true =>
          right
          refine ⟨m,Nat.le_of_lt lim,?_⟩
          intro i
          unfold cut
          by_cases p : m≤i.val
          · exact (mono x i p h).trans (decide_eq_true p).symm
          exact (z i (Nat.lt_of_not_ge p)).trans (decide_eq_false p).symm
      exact .inr g
  rcases aux n (Nat.le_refl _) with h|g
  · exact ⟨n,Nat.le_refl _,fun i=>(h i i.isLt).trans (decide_eq_false (Nat.not_le_of_lt i.isLt)).symm⟩
  exact g

theorem win_transfer {R : Type} (other : R → Fin n → Bool)
    (represent : ∀ q, ∃ y, ∀ i,read q i=other y i)
    (tree : Tree Q n) (w v : Weight n) (same : ∀ i, w i=v i) (win : Wins read tree w) :
    Solves other v (depth tree) := by
  induction tree generalizing w v with
  | leaf a =>
    change ∀ i,0<w i → i=a at win
    exact ⟨.leaf a,Nat.zero_le _,fun i p=>win i (by rw [same i];exact p)⟩
  | ask q l r il ir =>
    obtain ⟨y,h⟩ := represent q
    have e (b : Bool) (i) : after w (read q) b i=after v (other y) b i := by
      unfold after
      rw [h i,same i]
    obtain ⟨u,a,x⟩ := il _ _ (e false) win.1
    obtain ⟨z,b,t⟩ := ir _ _ (e true) win.2
    refine ⟨.ask y u z,Nat.succ_le_succ ?_,x,t⟩
    change (if depth u ≤ depth z then depth z else depth u) ≤ max (depth l) (depth r)
    split
    · exact Nat.le_trans b (both ..).2
    exact Nat.le_trans a (both ..).1

theorem and_truth {a b : Bool} : (a && b)=true ↔ a=true ∧ b=true := by
  constructor
  · cases a with
    | false => intro e;exact nomatch e
    | true => intro e;exact ⟨rfl,e⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem test_ok (inh : Fin n) (k) (w : Weight n) :
    testCuts k w=true ↔ Solves cut w k := by
  have tip (v : Weight n) (m) (z : vol 0 v ≤ 1) : Solves cut v m := by
    cases seek (fun x=>0 < v x) (fun _=>inferInstance) with
    | mk o h =>
      cases o with
      | none => exact ⟨.leaf inh,Nat.zero_le _,fun x p=>False.elim (h x x.isLt p)⟩
      | some a => exact ⟨.leaf a,Nat.zero_le _,fun x p=>unique v z x a p h.1⟩
  induction k generalizing w with
  | zero =>
    constructor
    · exact fun h=>tip w 0 (of_decide_eq_true h)
    rintro ⟨tree,h,win⟩
    exact decide_eq_true (sphere_bound cut tree w win 0 h)
  | succ k ih =>
    rw [testCuts]
    split
    · by_cases h : vol 0 w ≤ 1
      · rw [decide_eq_true h]
        exact ⟨fun _=>tip w _ h,fun _=>rfl⟩
      rw [decide_eq_false h,Bool.false_or]
      apply (scan_spec ..).trans
      constructor
      · rintro ⟨j,_,p⟩
        obtain ⟨x,y⟩ := and_truth.mp p
        obtain ⟨l,lo,a⟩ := (ih _).mp x
        obtain ⟨r,hi,b⟩ := (ih _).mp y
        refine ⟨.ask j l r,Nat.succ_le_succ ?_,a,b⟩
        change (if depth l ≤ depth r then depth r else depth l) ≤ k
        split
        · exact hi
        exact lo
      rintro ⟨tree,le,g⟩
      cases tree with
      | leaf a => exact False.elim (h (sphere_bound cut (.leaf a) w g 0 (Nat.le_refl _)))
      | ask q l r =>
        have eq := Nat.le_of_succ_le_succ le
        obtain ⟨j,hj,e⟩ := first_threshold (cut q) (fun i u p a=>
          decide_eq_true (Nat.le_trans (of_decide_eq_true a) p))
        have same (b : Bool) (i) : after w (cut q) b i=after w (cut j) b i := by
          unfold after
          rw [e i]
        have x := win_transfer (n:=n) cut cut (fun z=>⟨z,fun _=>rfl⟩)
        obtain ⟨u,a,gu⟩ := x l _ _ (same false) g.1
        obtain ⟨v,b,gv⟩ := x r _ _ (same true) g.2
        exact ⟨j,hj,and_truth.mpr
          ⟨(ih _).mpr ⟨u,Nat.le_trans a (Nat.le_trans (both ..).1 eq),gu⟩,
           (ih _).mpr ⟨v,Nat.le_trans b (Nat.le_trans (both ..).2 eq),gv⟩⟩⟩
    next h =>
      constructor
      · intro e;exact nomatch e
      rintro ⟨tree,le,g⟩
      exact False.elim (h (sphere_bound cut tree w g _ le))

#print axioms test_ok
#print axioms first_threshold
#print axioms win_transfer


variable {r d : Body} {j : Nat}
def ladder (r d : Body) (j : Nat) (i : Fin (n+1)) := level r d j i.val

theorem lower_dp (s : Ready r d j) (power : Body.app d=width r n)
    (w : Weight (count r d 0 j)) (k)
    (win : Solves (flag s) w k) :
    testCuts k (fun i : Fin (n+1)=>w (ladder r d j i))=true := by
  let f := ladder (n:=n) r d j
  have inj (a b) (e : f a=f b) : a=b := Fin.ext (level_inj s power _ _
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) e)
  obtain ⟨tree,g,h⟩ := win
  obtain ⟨u,t,z⟩ := restrict_solve (flag s) f inj w tree h
  have represent (q : List (Letter r)) : ∃ y,∀ i, flag s q (f i)=cut y i := by
    obtain ⟨y,_,e⟩ := first_threshold (fun i=>flag s q (f i)) (fun i a l=>
      level_mono s power _ _ l (Nat.le_of_lt_succ a.isLt) q)
    exact ⟨y,e⟩
  obtain ⟨v,b,o⟩ := win_transfer (fun q i=>flag s q (f i)) cut represent u _ _
    (fun _=>rfl) z
  exact (test_ok ⟨0,Nat.succ_pos _⟩ _ _).mpr ⟨v,Nat.le_trans b (Nat.le_trans t g),o⟩

#print axioms lower_dp

theorem ladder_onto (s : Ready r d j) (power : Body.app d=width r n) (x : Label r d j) :
    ∃ i : Fin (n+1), ladder r d j i=x := by
  let f := ladder (n:=n) r d j
  let g (u : Nat) := if h : u<n+1 then f ⟨u,h⟩ else x
  have inj (a b) (e : f a=f b) : a=b := Fin.ext (level_inj s power _ _
    (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ b.isLt) e)
  have eq := PowerPanel.pure_count s power
  obtain ⟨i,u,l,b,e⟩ := PrimeOrbit.pigeon (n+1) (fun u=>(g u).val)
    (fun u _=>Nat.lt_of_lt_of_eq (g u).isLt eq)
  have z : g i=g u := Fin.ext e
  have a := Nat.lt_of_lt_of_le l b
  unfold g at z
  rw [dif_pos a] at z
  rcases Nat.eq_or_lt_of_le b with y|y
  · rw [dif_neg (Nat.not_lt_of_ge (Nat.le_of_eq y.symm))] at z
    exact ⟨⟨i,a⟩,z⟩
  rw [dif_pos y] at z
  exact False.elim (Nat.ne_of_lt l (congrArg Fin.val (inj _ _ z)))

theorem realize (s : Ready r d j) (power : Body.app d=width r n)
    (u : Nat) (l : u≤n) :
    ∃ q, ∀ i : Fin (n+1),flag s q (ladder r d j i)=cut u i := by
  cases u with
  | zero =>
    exact ⟨zeros r n,fun i=>(last_true s power _).trans (decide_eq_true (Nat.zero_le _)).symm⟩
  | succ u =>
    have split (a b : Nat) (h : a≤b) : ∃ m,b=a+m := by
      induction h with
      | refl => exact ⟨0,rfl⟩
      | step _ ih =>
        obtain ⟨t,e⟩ := ih
        exact ⟨t+1,congrArg Nat.succ e⟩
    obtain ⟨m,e⟩ := split (u+1) n l
    have y := PowerPanel.one_word r u m
    have link (t) : flag s (zeros r m) (level r d j t)=true ↔ hit r (u+1+m) (width r t) (zeros r m) :=
      (passes ..).trans (PowerPanel.interpreted s (power.trans (congrArg (width r) e)) _ _)
    refine ⟨zeros r m,?_⟩
    intro i
    by_cases g : u+1≤i.val
    · exact (level_mono s power (u+1) i.val g (Nat.le_of_lt_succ i.isLt) _
        ((link _).mpr y.1)).trans (decide_eq_true g).symm
    unfold cut
    rw [decide_eq_false g]
    cases z : flag s (zeros r m) (ladder r d j i) with
    | false => rfl
    | true =>
      exact False.elim (y.2.1 ((link _).mp (level_mono s power i.val u
        (Nat.le_of_lt_succ (Nat.lt_of_not_ge g)) (Nat.le_of_lt l) _ z)))

theorem upper_tree (s : Ready r d j) (power : Body.app d=width r n)
    (tree : Tree Nat (n+1)) (v : Weight (n+1)) (w : Weight (count r d 0 j))
    (eq : ∀ i,v i=w (ladder r d j i)) (win : Wins cut tree v) :
    Solves (flag s) w (depth tree) := by
  induction tree generalizing v w with
  | leaf a =>
    change ∀ i,0<v i → i=a at win
    refine ⟨.leaf (ladder r d j a),Nat.zero_le _,?_⟩
    intro x h
    obtain ⟨i,g⟩ := ladder_onto s power x
    have e := win i (by rw [eq,g];exact h)
    exact g.symm.trans (congrArg (ladder r d j) e)
  | ask q l r' il ir =>
    by_cases p : q≤n
    · obtain ⟨z,e⟩ := realize s power q p
      have link (b) (i) :
          after v (cut q) b i=after w (flag s z) b (ladder r d j i) := by
        unfold after
        rw [e,eq]
      obtain ⟨u,a,x⟩ := il _ _ (link false) win.1
      obtain ⟨b,c,y⟩ := ir _ _ (link true) win.2
      refine ⟨.ask z u b,Nat.succ_le_succ ?_,x,y⟩
      change (if depth u ≤ depth b then depth b else depth u) ≤ max (depth l) (depth r')
      split
      · exact Nat.le_trans c (both ..).2
      exact Nat.le_trans a (both ..).1
    have same (i) : after v (cut q) false i=w (ladder r d j i) := by
      have f : ¬q≤i.val := fun g=>p (Nat.le_trans g (Nat.le_of_lt_succ i.isLt))
      rw [after,cut,decide_eq_false f,if_pos rfl,eq]
    obtain ⟨u,h,g⟩ := il _ w same win.1
    exact ⟨u,Nat.le_succ_of_le (Nat.le_trans h (both ..).1),g⟩

theorem physical_dp (s : Ready r d j) (power : Body.app d=width r n)
    (w : Weight (count r d 0 j)) (k) :
    testCuts k (fun i : Fin (n+1)=>w (ladder r d j i))=true ↔ Solves (flag s) w k := by
  refine ⟨?_,lower_dp s power w k⟩
  intro h
  obtain ⟨tr,le,g⟩ := (test_ok ⟨0,Nat.succ_pos _⟩ _ _).mp h
  obtain ⟨u,l,f⟩ := upper_tree s power tr _ w (fun _=>rfl) g
  exact ⟨u,Nat.le_trans l le,f⟩

#print axioms ladder_onto
#print axioms realize
#print axioms upper_tree
#print axioms physical_dp

def fixed (read : Nat → Fin n → Bool) : Nat → Weight n → Bool
 | 0,w => decide (vol 0 w ≤ 1)
 | k+1,w => fixed read k (after w (read k) false) && fixed read k (after w (read k) true)

theorem fixed_ok (ask : Nat → Fin n → Bool) (inh : Fin n) (k : Nat)
    (w : Weight n) (h : fixed ask k w=true) : Solves ask w k := by
  induction k generalizing w with
  | zero => exact (test_ok inh 0 w).mp h |>.elim (fun tr e=>by
      cases tr with
      | leaf a => exact ⟨.leaf a,Nat.le_refl _,e.2⟩
      | ask _ _ _ => exact False.elim (Nat.not_lt_zero _ e.1))
  | succ k ih =>
    rw [fixed] at h
    obtain ⟨l,lo,a⟩ := ih _ (and_truth.mp h).1
    obtain ⟨r,hi,b⟩ := ih _ (and_truth.mp h).2
    refine ⟨.ask k l r,Nat.succ_le_succ ?_,a,b⟩
    change (if depth l ≤ depth r then depth r else depth l) ≤ k
    split
    · exact hi
    exact lo

-- Three data bits and three pairwise parities.
def parityWord (q : Nat) (i : Fin 8) : Bool :=
  let a := decide (i.val%2=1)
  let b := decide (i.val/2%2=1)
  let c := decide (i.val/4=1)
  match q with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => a != b
  | 4 => b != c
  | _ => c != a

theorem six_unrestricted : Solves parityWord (fun _=>2) 6 :=
  fixed_ok _ ⟨0,Nat.succ_pos _⟩ _ _ rfl
#print axioms six_unrestricted
set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem eight_bad : testCuts 6 (fun _ : Fin 8=>2)=false := by rfl
#print axioms eight_bad

theorem initial_eight (s : Ready r d j) (power : Body.app d=width r 7) :
    Solves parityWord (fun _=>2) 6 ∧
    ¬Solves (flag s) (fun _=>2) 6 ∧ Solves (flag s) (fun _=>2) 7 := by
  refine ⟨six_unrestricted,?_,adaptive_budget s power 1 3 (Nat.le_refl _)⟩
  intro g
  exact Bool.false_ne_true (eight_bad.symm.trans (lower_dp s power _ _ g))

#print axioms initial_eight
end FreeProofAction.PanelDesign.Adaptive

