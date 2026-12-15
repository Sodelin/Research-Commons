import PowerAddress
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
variable {n : Nat}

def joinRow (f g : Row n) (b : Bool) : Row (n+n+1) := fun i=>
  if l : i.val<n then f ⟨i.val,l⟩ else
  if h : i.val-n<n then g ⟨i.val-n,h⟩ else b

def idxL (i : Fin n) : Fin (n+n+1) := ⟨i.val,Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right ..))⟩
def idxR (i : Fin n) : Fin (n+n+1) := ⟨i.val+n,Nat.lt_succ_of_lt (Nat.add_lt_add_right i.isLt n)⟩
def idxT (n : Nat) : Fin (n+n+1) := ⟨n+n,Nat.lt_succ_self _⟩

theorem left_read (f g : Row n) (b : Bool) (i : Fin n) : joinRow f g b (idxL i)=f i :=
  dif_pos i.isLt

theorem right_read (f g : Row n) (b : Bool) (i : Fin n) : joinRow f g b (idxR i)=g i := by
  unfold joinRow idxR
  rw [dif_neg (Nat.not_lt_of_ge (Nat.le_add_left n i.val))]
  have h : i.val+n-n<n := by rw [minus_self];exact i.isLt
  rw [dif_pos h,show (⟨i.val+n-n,h⟩ : Fin n)=i from Fin.ext (minus_self ..)]

theorem top_read (f g : Row n) (b : Bool) : joinRow f g b (idxT n)=b := by
  unfold joinRow idxT
  rw [dif_neg (Nat.not_lt_of_ge (Nat.le_add_left n n))]
  have h : ¬n+n-n<n := by rw [minus_self];exact Nat.lt_irrefl _
  rw [dif_neg h]

theorem join_count (f g : Row n) (b : Bool) :
    countOn (joinRow f g b)=countOn f + countOn g + (if b then 1 else 0) := by
  let u := bit (joinRow f g b)
  have a (k) (e : k≤n+n+1) (l : k≤n) : stock u k e=stock (bit f) k l := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stock,stock,ih _ (Nat.le_of_lt l)]
      have s : u ⟨k,e⟩=bit f ⟨k,l⟩ :=
        congrArg (fun x : Bool=>if x then 1 else 0) (left_read f g b ⟨k,l⟩)
      rw [s]
  have c (k) (e : k+n≤n+n+1) (l : k≤n) :
      stock u (k+n) e=countOn f + stock (bit g) k l := by
    induction k with
    | zero =>
      have h := a n (Nat.le_succ_of_le (Nat.le_add_right ..)) (Nat.le_refl _)
      generalize t : 0+n = j at e ⊢
      have w := t.symm.trans (Nat.zero_add n)
      clear t;subst j;exact h
    | succ k ih =>
      generalize w : k+1+n = j at e ⊢
      have t := w.symm.trans (Nat.succ_add k n)
      clear w;subst j
      have r : k+n+1≤n+n+1 := Nat.succ_le_succ (Nat.add_le_add_right (Nat.le_of_lt l) _)
      have s : u ⟨k+n,r⟩=bit g ⟨k,l⟩ :=
        congrArg (fun x : Bool=>if x then 1 else 0) (right_read f g b ⟨k,l⟩)
      have x := ih (Nat.le_of_lt r) (Nat.le_of_lt l)
      rw [stock,stock]
      rw [x,s,Nat.add_assoc]
  have d := c n (Nat.le_succ _) (Nat.le_refl _)
  change stock u (n+n+1) _ = _
  rw [stock,d,show u ⟨n+n,_⟩=(if b then 1 else 0) from congrArg
    (fun x : Bool=>if x then 1 else 0) (top_read f g b)]
  rfl
#print axioms join_count

def move (r : Fin n → Fin (n+n+1)) : Policy n → Policy (n+n+1)
  | .stop b => .stop b
  | .ask i a b => .ask (r i) (move r a) (move r b)

theorem move_height (r : Fin n → Fin (n+n+1)) (p : Policy n) :
    height (move r p)=height p := by
  induction p with
  | stop => rfl
  | ask i a b x y => rw [move,height,height,x,y]

theorem move_reads (r : Fin n → Fin (n+n+1)) (p : Policy n)
    (g : Row (n+n+1)) (f : Row n) (h : ∀ i,g (r i)=f i) :
    readRow g (move r p)=readRow f p := by
  induction p with
  | stop => rfl
  | ask i a b x y => rw [move,readRow,readRow,h,x,y]

def DenseAt (m : Nat) (xs : List (Row n)) (j : Nat) :=
  ∃ f,f∈xs ∧ ∃ g,g∈xs ∧ countOn f=m ∧ countOn g=m+1 ∧ ∀ i : Fin n,f i≠g i → i.val=j

theorem splice {m d : Nat} (xs : List (Row n)) (ne : 0<n) (a : Can (m+1) d xs)
    (t : ∀ j,j<n → DenseAt m xs j) :
    ∃ ys : List (Row (n+n+1)),Can (m+1+ m+1) (d+1) ys ∧
      ∀ j,j<n+n+1 → DenseAt (m+1+m) ys j := by
  obtain ⟨p,h,ok⟩ := a
  obtain ⟨f,x,g,y,l,r,_⟩ := t 0 ne
  let L := fun u=>joinRow u g false
  let R := fun u=>joinRow f u true
  let ys := xs.map L ++ xs.map R
  have keepL (u) (s : u∈xs) : L u∈ys := (cat ..).mpr (Or.inl ((mapped ..).mpr ⟨u,s,rfl⟩))
  have keepR (u) (s : u∈xs) : R u∈ys := (cat ..).mpr (Or.inr ((mapped ..).mpr ⟨u,s,rfl⟩))
  have counts (u) : countOn (L u)=m+1+countOn u ∧ countOn (R u)=m+1+countOn u := by
    unfold L R
    rw [join_count,join_count,l,r,Nat.add_comm (countOn u),Nat.succ_add]
    exact ⟨rfl,rfl⟩
  have equal (u : Row n) (v : Row (n+n+1)) (e : countOn v=m+1+countOn u) :
      verdict (m+1) u=verdict (m+1+m+1) v := by
    unfold verdict;rw [e]
    by_cases c : m+1≤countOn u
    · rw [decide_eq_true c,decide_eq_true (show m+1+m+1≤m+1+countOn u from Nat.add_le_add_left c (m+1))]
    have bad : ¬m+1+m+1≤m+1+countOn u := by
      intro z
      exact Nat.not_succ_le_self _ (Nat.le_trans z (Nat.add_le_add_left (Nat.le_of_not_gt c) _))
    rw [decide_eq_false c,decide_eq_false bad]
  refine ⟨ys,⟨.ask (idxT n) (move idxL p) (move idxR p),?_,?_⟩,?_⟩
  · rw [height,move_height,move_height]
    apply Nat.succ_le_succ
    change (if _ then _ else _)≤d
    split <;> exact h
  · intro v u
    rcases (cat ..).mp u with s|s
    · obtain ⟨w,z,rfl⟩ := (mapped ..).mp s
      unfold L
      rw [readRow,top_read,if_neg Bool.false_ne_true,move_reads idxL p _ w (left_read w g false),ok w z]
      exact equal w _ (counts w).1
    obtain ⟨w,z,rfl⟩ := (mapped ..).mp s
    unfold R
    rw [readRow,top_read,if_pos rfl,move_reads idxR p _ w (right_read f w true),ok w z]
    exact equal w _ (counts w).2
  intro j e
  by_cases c : j<n
  · obtain ⟨u,b,v,z,i,o,w⟩ := t j c
    refine ⟨_,keepL u b,_,keepL v z,by rw [(counts u).1,i],by rw [(counts v).1,o];rfl,?_⟩
    intro s diff
    unfold L joinRow at diff
    split at diff
    next q => exact w ⟨s.val,q⟩ diff
    exact (diff rfl).elim
  have jn := Nat.le_of_not_gt c
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with top|inside
  · refine ⟨_,keepL f x,_,keepR g y,by rw [(counts f).1,l],by rw [(counts g).2,r];rfl,?_⟩
    intro s diff
    unfold L R joinRow at diff
    split at diff
    · exact (diff rfl).elim
    next v =>
      split at diff
      · exact (diff rfl).elim
      next u =>
        apply Eq.trans _ top.symm
        have jx := Nat.add_le_add_right (Nat.le_of_not_gt u) n
        rw [diff_plus (Nat.le_of_not_gt v)] at jx
        exact Nat.le_antisymm (Nat.le_of_lt_succ s.isLt) jx
  have small : j-n<n := by
    apply Nat.lt_of_not_ge
    intro w
    have b := Nat.add_le_add_right w n
    rw [diff_plus jn] at b
    exact Nat.not_lt_of_ge b inside
  obtain ⟨u,b,v,z,i,o,w⟩ := t _ small
  refine ⟨_,keepR u b,_,keepR v z,by rw [(counts u).2,i],by rw [(counts v).2,o];rfl,?_⟩
  intro s diff
  unfold R joinRow at diff
  split at diff
  · exact (diff rfl).elim
  next q =>
    split at diff
    next d =>
      have h := congrArg (fun x=>x+n) (w ⟨s.val-n,d⟩ diff)
      change s.val-n+n=j-n+n at h
      rw [diff_plus (Nat.le_of_not_gt q),diff_plus jn] at h
      exact h
    exact (diff rfl).elim
#print axioms splice

theorem full (k : Nat) :
    ∃ xs : List (Row (cap (k+1))),Can (cap k+1) (k+1) xs ∧
      ∀ j,j<cap (k+1) → DenseAt (cap k) xs j := by
  induction k with
  | zero =>
    let i : Fin 1 := ⟨0,Nat.le_refl _⟩
    let f : Row 1 := fun _=>false
    let g : Row 1 := fun _=>true
    refine ⟨[f,g],⟨.ask i (.stop false) (.stop true),Nat.le_refl _,?_⟩,?_⟩
    · intro u h
      cases h with
      | head => rfl
      | tail _ h =>
        cases h with
        | head => rfl
        | tail _ h => nomatch h
    intro j l
    refine ⟨f,.head _,g,.tail _ (.head _),rfl,rfl,?_⟩
    intro a _
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ l)).symm
  | succ k ih =>
    obtain ⟨xs,a,h⟩ := ih
    have ne : 0<cap (k+1) := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Nat.le_add_right ..)
    have t := splice xs ne a h
    have e : cap (k+1+1)=cap (k+1)+cap (k+1)+1 := Nat.succ_add .. 
    rw [e];exact t

theorem tight (k : Nat) :
    ∃ xs : List (Row (cap (k+1))),
      (Can (cap k+1) (k+1) xs ∧ ∀ d,Can (cap k+1) d xs → k+1≤d) ∧
      (Fixed (cap k+1) xs (cap (k+1)) ∧ ∀ d,Fixed (cap k+1) xs d → cap (k+1)≤d) ∧
      (∀ j,j<cap (k+1) → DenseAt (cap k) xs j) := by
  obtain ⟨xs,a,h⟩ := full k
  have hard (d) (t : Fixed (cap k+1) xs d) : cap (k+1)≤d := by
    obtain ⟨q,l,hits⟩ := (fixed_iff ..).mp t
    apply Nat.le_trans _ l
    apply covered
    intro j r
    obtain ⟨f,x,g,y,o,z,w⟩ := h j r
    have diff : verdict (cap k+1) f ≠ verdict (cap k+1) g := by
      unfold verdict; rw [o,z,decide_eq_true (Nat.le_refl _),decide_eq_false (Nat.not_succ_le_self _)]
      exact Bool.false_ne_true
    obtain ⟨i,c,v⟩ := hits f x g y diff
    exact ⟨i,c,w i v⟩
  refine ⟨xs,⟨a,?_⟩,⟨simulate a,hard⟩,h⟩
  intro d t
  apply Nat.lt_of_not_ge
  intro l
  exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.le_add_right (cap k+1) (cap k))
    (Nat.le_trans (hard _ (simulate t)) (cap_mono l)))
#print axioms full
#print axioms tight
end FreeProofAction.PanelDesign.Adaptive.Memo.Across.Pos
