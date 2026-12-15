import PowerHitting
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
variable {n : Nat}

def span : Policy n → List (Fin n)
  | .stop _ => []
  | .ask i a b => i :: (span a ++ span b)

theorem cat {α : Type} (xs ys : List α) (x : α) :
    x∈xs++ys ↔ x∈xs ∨ x∈ys := by
  induction xs with
  | nil => exact ⟨Or.inr,fun t=>t.elim (fun h=>nomatch h) id⟩
  | cons a xs ih =>
    constructor
    · intro t
      cases t with
      | head => exact Or.inl (.head _)
      | tail _ h => exact (ih.mp h).elim (fun l=>Or.inl (.tail _ l)) Or.inr
    rintro (l|r)
    · cases l with
      | head => exact .head _
      | tail _ h => exact .tail _ (ih.mpr (Or.inl h))
    exact .tail _ (ih.mpr (Or.inr r))

theorem cap_mono {a b : Nat} (l : a≤b) : cap a≤cap b := by
  induction l with
  | refl => exact Nat.le_refl _
  | step h ih => exact Nat.le_trans (Nat.le_succ_of_le ih) (Nat.le_add_right ..)

theorem flatten (p : Policy n) :
    (span p).length ≤ cap (height p) ∧
    ∀ f g,readRow f p ≠ readRow g p → ∃ i,i∈span p ∧ f i≠g i := by
  induction p with
  | stop b => exact ⟨Nat.le_refl _,fun _ _ t=>(t rfl).elim⟩
  | ask i a b x y =>
    constructor
    · rw [span,List.length_cons,appended,height,cap,Nat.succ_add]
      exact Nat.succ_le_succ (Nat.add_le_add
        (Nat.le_trans x.1 (cap_mono (both ..).1)) (Nat.le_trans y.1 (cap_mono (both ..).2)))
    intro f g h
    by_cases t : f i=g i
    · rw [readRow,readRow,t] at h
      split at h
      · obtain ⟨j,l,s⟩ := y.2 f g h
        exact ⟨j,.tail _ ((cat ..).mpr (Or.inr l)),s⟩
      obtain ⟨j,l,s⟩ := x.2 f g h
      exact ⟨j,.tail _ ((cat ..).mpr (Or.inl l)),s⟩
    exact ⟨i,.head _,t⟩

theorem simulate {m d : Nat} {xs : List (Row n)} (h : Can m d xs) : Fixed m xs (cap d) := by
  obtain ⟨p,l,t⟩ := h
  obtain ⟨s,g⟩ := flatten p
  apply (fixed_iff ..).mpr
  refine ⟨span p,Nat.le_trans s (cap_mono l),?_⟩
  intro f a u b opp
  exact g f u (by rw [t f a,t u b];exact opp)
#print axioms simulate

def size (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => size n k + 2

def pad (f : Row n) (b : Bool) : Row (n+2) :=
  fun i=> if l : i.val<n then f ⟨i.val,l⟩ else if i.val=n then b else !b

def lift : Policy n → Policy (n+2)
  | .stop b => .stop b
  | .ask i a b => .ask ⟨i.val,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt i.isLt)⟩ (lift a) (lift b)

theorem lift_ok (p : Policy n) (f : Row n) (b : Bool) :
    height (lift p)=height p ∧ readRow (pad f b) (lift p)=readRow f p := by
  induction p with
  | stop => exact ⟨rfl,rfl⟩
  | ask i a c x y =>
    rw [lift,height,height,x.1,y.1,readRow,readRow,x.2,y.2]
    unfold pad
    rw [dif_pos i.isLt];exact ⟨rfl,rfl⟩

theorem pad_count (f : Row n) (b : Bool) :
    countOn (pad f b)=countOn f + 1 := by
  have h (k) (l : k≤n) (e : k≤n+2) : stock (bit (pad f b)) k e=stock (bit f) k l := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stock,stock,ih (Nat.le_of_lt l)]
      unfold bit pad;rw [dif_pos (show k<n from l)]
  unfold countOn total
  rw [stock,stock,h n (Nat.le_refl _)]
  have u : pad f b ⟨n,Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩=b := by
    unfold pad;rw [dif_neg (Nat.lt_irrefl n),if_pos rfl]
  have v : pad f b ⟨n+1,Nat.lt_succ_self _⟩=(!b) := by
    unfold pad;rw [dif_neg (Nat.not_lt_of_ge (Nat.le_succ n)),if_neg (Nat.succ_ne_self n)]
  unfold bit
  rw [u,v]
  cases b <;> rfl
#print axioms lift_ok
#print axioms pad_count

def PairAt (m : Nat) (xs : List (Row n)) (j : Nat) :=
  ∃ f,f∈xs ∧ ∃ g,g∈xs ∧ verdict m f≠verdict m g ∧ ∀ i : Fin n,f i≠g i → i.val=j

theorem mapped {α β : Type} (p : α→β) (xs : List α) (y : β) :
    y∈xs.map p ↔ ∃ x,x∈xs ∧ p x=y := by
  induction xs with
  | nil => exact ⟨(fun h=>nomatch h),fun ⟨_,h,_⟩=>nomatch h⟩
  | cons a xs ih =>
    constructor
    · intro t
      cases t with
      | head => exact ⟨a,.head _,rfl⟩
      | tail _ h =>
        obtain ⟨x,l,e⟩ := ih.mp h
        exact ⟨x,.tail _ l,e⟩
    rintro ⟨x,l,rfl⟩
    cases l with
    | head => exact .head _
    | tail _ t => exact .tail _ (ih.mpr ⟨x,t,rfl⟩)

theorem pad_verdict (f : Row n) (m : Nat) (b : Bool) :
    verdict (m+1) (pad f b)=verdict m f := by
  unfold verdict
  rw [pad_count]
  by_cases l : m≤countOn f
  · rw [decide_eq_true l,decide_eq_true (Nat.succ_le_succ l)]
  rw [decide_eq_false l,decide_eq_false (show ¬m+1≤countOn f+1 from fun t=>l (Nat.le_of_succ_le_succ t))]

theorem pair_up {m j : Nat} {xs : List (Row n)} (p : PairAt m xs j)
    {ys : List (Row (n+2))} (b : Bool) (keep : ∀ f,f∈xs → pad f b∈ys) :
    PairAt (m+1) ys j := by
  obtain ⟨f,l,g,r,o,t⟩ := p
  refine ⟨_,keep _ l,_,keep _ r,?_,?_⟩
  · rw [pad_verdict,pad_verdict];exact o
  intro i h
  unfold pad at h
  split at h
  next v => exact t ⟨i.val,v⟩ h
  exact (h rfl).elim

def Signal (n m : Nat) {w : Nat} (xs : List (Row w)) :=
  ∀ f,f∈xs → (verdict m f=true ↔ ∃ i : Fin w,i.val<n ∧ f i=true)

theorem build (k l : Nat) (e : l+(cap k+1)≤n) :
    ∃ xs : List (Row (size n k)), Can (k+1) (k+1) xs ∧ Signal n (k+1) xs ∧
      ∀ j,l≤j → j<l+(cap k+1) → PairAt (k+1) xs j := by
  induction k generalizing l with
  | zero =>
    let i : Fin n := ⟨l,e⟩
    let f : Row n := fun _=>false
    let g : Row n := put f i true
    have a : verdict 1 f=false := by
      have x : countOn f=0 := (count_congr _ (band n 0)
        (fun j=>(decide_eq_false (Nat.not_lt_zero j.val)).symm)).trans (band_count _ (Nat.zero_le n))
      unfold verdict;rw [x];rfl
    have b : g i=true := if_pos rfl
    have y : verdict 1 g=true := by
      have z (r) (h : r≤n) (p : i.val<r) : 1≤stock (bit g) r h := by
        induction r with
        | zero => exact (Nat.not_lt_zero _ p).elim
        | succ r ih =>
          rw [stock]
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ p) with v|v
          · rw [show (⟨r,h⟩ : Fin n)=i from Fin.ext v.symm,show bit g i=1 from if_pos b]
            exact Nat.succ_le_succ (Nat.zero_le _)
          exact Nat.le_trans (ih _ v) (Nat.le_add_right ..)
      exact decide_eq_true (z n _ i.isLt)
    refine ⟨[f,g],⟨.ask i (.stop false) (.stop true),Nat.le_refl _,?_⟩,?_,?_⟩
    · intro u h
      cases h with
      | head => exact a.symm
      | tail _ h =>
        cases h with
        | head => rw [readRow,b,y];rfl
        | tail _ h => nomatch h
    · intro u h
      cases h with
      | head =>
        rw [a];exact ⟨(fun v=>nomatch v),fun ⟨_,_,t⟩=>t⟩
      | tail _ h =>
        cases h with
        | head => exact ⟨fun _=>⟨i,i.isLt,b⟩,fun _=>y⟩
        | tail _ h => nomatch h
    intro j p q
    refine ⟨f,.head _,g,.tail _ (.head _),?_,?_⟩
    · rw [a,y];exact Bool.false_ne_true
    intro u h
    have s : u=i := by
      by_cases t : u=i
      · exact t
      exact (h (show g u=f u from if_neg t).symm).elim
    exact (congrArg Fin.val s).trans (Nat.le_antisymm p (Nat.le_of_lt_succ q))
  | succ k ih =>
    rw [cap_step,← Nat.add_assoc] at e
    obtain ⟨xs,⟨p,a,x⟩,sx,tx⟩ := ih l (Nat.le_trans (Nat.le_add_right ..) e)
    obtain ⟨ys,⟨q,b,y⟩,sy,ty⟩ := ih _ e
    let i : Fin (size n k+2) := ⟨size n k,Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩
    let zs := xs.map (fun f=>pad f false) ++ ys.map (fun f=>pad f true)
    refine ⟨zs,⟨.ask i (lift p) (lift q),?_,?_⟩,?_,?_⟩
    · rw [height,(lift_ok p (fun _=>false) false).1,(lift_ok q (fun _=>false) false).1]
      apply Nat.succ_le_succ
      change (if _ then _ else _)≤_
      split;exact b;exact a
    · intro f h
      have addr (g : Row (size n k)) (c : Bool) : pad g c i=c := by
        unfold pad i;rw [dif_neg (Nat.lt_irrefl _),if_pos rfl]
      rcases (cat ..).mp h with u|u
      · obtain ⟨g,r,rfl⟩ := (mapped ..).mp u
        rw [readRow,addr,if_neg Bool.false_ne_true,(lift_ok ..).2,pad_verdict];exact x _ r
      obtain ⟨g,r,rfl⟩ := (mapped ..).mp u
      rw [readRow,addr,if_pos rfl,(lift_ok ..).2,pad_verdict];exact y _ r
    · have ext (f : Row (size n k)) (c : Bool)
          (t : verdict (k+1) f=true ↔ ∃ j,j.val<n ∧ f j=true) :
          verdict (k+2) (pad f c)=true ↔ ∃ j,j.val<n ∧ pad f c j=true := by
        have w : n≤size n k := by
          clear e ih xs ys p q a b x y sx sy tx ty i zs f t
          induction k with
          | zero => exact Nat.le_refl _
          | succ k ih => exact Nat.le_trans ih (Nat.le_add_right ..)
        rw [pad_verdict]
        apply t.trans
        constructor
        · rintro ⟨j,r,u⟩
          exact ⟨⟨j.val,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩,r,
            (show pad f c ⟨j.val,Nat.lt_succ_of_lt (Nat.lt_succ_of_lt j.isLt)⟩=f j from dif_pos j.isLt).trans u⟩
        rintro ⟨j,r,u⟩
        have v := Nat.lt_of_lt_of_le r w
        unfold pad at u;rw [dif_pos v] at u
        exact ⟨⟨j.val,v⟩,r,u⟩
      intro f h
      rcases (cat ..).mp h with u|u
      · obtain ⟨g,r,rfl⟩ := (mapped ..).mp u
        exact ext g _ (sx g r)
      obtain ⟨g,r,rfl⟩ := (mapped ..).mp u
      exact ext g _ (sy g r)
    intro j r s
    rw [cap_step,← Nat.add_assoc] at s
    by_cases c : j<l+(cap k+1)
    · exact pair_up (tx j r c) false (fun f u=>(cat ..).mpr (Or.inl ((mapped ..).mpr ⟨f,u,rfl⟩)))
    exact pair_up (ty j (Nat.le_of_not_gt c) s) true (fun f u=>(cat ..).mpr (Or.inr ((mapped ..).mpr ⟨f,u,rfl⟩)))
#print axioms build

theorem cutOne (q : List (Fin n)) (i : Fin n) (e : i∈q) :
    ∃ r : List (Fin n),r.length+1=q.length ∧ ∀ j,j∈q → j.val≠i.val → j∈r := by
  induction q with
  | nil => nomatch e
  | cons a q ih =>
    cases e with
    | head =>
      refine ⟨q,rfl,?_⟩
      intro j l t
      cases l with
      | head => exact (t rfl).elim
      | tail _ h => exact h
    | tail _ m =>
      obtain ⟨r,p,t⟩ := ih m
      refine ⟨a::r,congrArg Nat.succ p,?_⟩
      intro j l v
      cases l with
      | head => exact .head _
      | tail _ h => exact .tail _ (t j h v)

theorem covered (q : List (Fin n)) (k : Nat)
    (t : ∀ j,j<k → ∃ i,i∈q ∧ i.val=j) : k≤q.length := by
  induction k generalizing q with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    obtain ⟨i,e,rfl⟩ := t k (Nat.lt_succ_self _)
    obtain ⟨r,l,u⟩ := cutOne q i e
    rw [←l]
    apply Nat.succ_le_succ (ih r _)
    intro j h
    obtain ⟨a,s,w⟩ := t j (Nat.lt_succ_of_lt h)
    exact ⟨a,u a s (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq w) h)),w⟩

theorem prefixPlan (k : Nat) (e : k≤n) :
    ∃ q : List (Fin n),q.length=k ∧ ∀ i : Fin n,i.val<k → i∈q := by
  induction k with
  | zero => exact ⟨[],rfl,fun i l=>(Nat.not_lt_zero _ l).elim⟩
  | succ k ih =>
    obtain ⟨r,l,t⟩ := ih (Nat.le_of_lt e)
    refine ⟨⟨k,e⟩::r,congrArg Nat.succ l,?_⟩
    intro i h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with g|g
    · rw [show i=⟨k,e⟩ from Fin.ext g];exact .head _
    exact .tail _ (t _ g)

theorem exponential (k : Nat) :
    ∃ xs : List (Row (size (cap k+1) k)),
      (Can (k+1) (k+1) xs ∧ ∀ d,Can (k+1) d xs → k+1≤d) ∧
      (Fixed (k+1) xs (cap k+1) ∧ ∀ d,Fixed (k+1) xs d → cap k+1≤d) := by
  let u := cap k+1
  obtain ⟨xs,a,s,t⟩ := build (n:=u) k 0 (Nat.le_of_eq (Nat.zero_add _))
  have hard (d) (h : Fixed (k+1) xs d) : u≤d := by
    obtain ⟨q,l,hits⟩ := (fixed_iff ..).mp h
    apply Nat.le_trans _ l
    apply covered
    intro j r
    obtain ⟨f,x,g,y,o,z⟩ := t j (Nat.zero_le _) (by rw [Nat.zero_add];exact r)
    obtain ⟨i,c,v⟩ := hits f x g y o
    exact ⟨i,c,z i v⟩
  refine ⟨xs,⟨a,?_⟩,⟨?_,hard⟩⟩
  · intro d h
    exact Nat.lt_of_not_ge (fun l=>Nat.not_succ_le_self _ (Nat.le_trans (hard _ (simulate h)) (cap_mono l)))
  have w (r) : u≤size u r := by
    induction r with
    | zero => exact Nat.le_refl _
    | succ r ih => exact Nat.le_trans ih (Nat.le_add_right ..)
  obtain ⟨q,l,p⟩ := prefixPlan u (w k)
  apply (fixed_iff ..).mpr
  refine ⟨q,Nat.le_of_eq l,?_⟩
  intro f x g y o
  have diff (b c : Row (size u k)) (z : b∈xs) (v : c∈xs)
      (e : verdict (k+1) b=true) (j : verdict (k+1) c=false) :
      ∃ i,i∈q ∧ b i≠c i := by
    obtain ⟨i,h,r⟩ := (s b z).mp e
    refine ⟨i,p i h,?_⟩
    intro same
    exact Bool.false_ne_true (j.symm.trans ((s c v).mpr ⟨i,h,same.symm.trans r⟩))
  cases e : verdict (k+1) f <;> cases j : verdict (k+1) g
  · exact (o (e.trans j.symm)).elim
  · obtain ⟨i,r,h⟩ := diff g f y x j e
    exact ⟨i,r,fun u=>h u.symm⟩
  · exact diff f g x y e j
  exact (o (e.trans j.symm)).elim
#print axioms exponential
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
