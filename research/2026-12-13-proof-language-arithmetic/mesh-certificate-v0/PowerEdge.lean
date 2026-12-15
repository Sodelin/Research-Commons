import PowerEvasive
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across
variable {m n : Nat}

def mix (lo hi : Fin n → Bool) (k : Nat) : Fin n → Bool :=
  fun i=>if i.val<k then hi i else lo i

theorem intermediate (lo hi : Fin n → Bool) (bound : Below lo hi) (a : countOn lo≤m)
    (b : m≤countOn hi) : ∃ f,Below lo f ∧ Below f hi ∧ countOn f=m := by
  have step (k : Nat) (h : k≤n) (c : m≤countOn (mix lo hi k)) :
      ∃ f,Below lo f ∧ Below f hi ∧ countOn f=m := by
    induction k with
    | zero =>
      rw [count_congr (mix lo hi 0) lo (fun i=>if_neg (Nat.not_lt_zero _))] at c
      exact ⟨lo,fun _ t=>t,bound,Nat.le_antisymm a c⟩
    | succ k ih =>
      by_cases d : m≤countOn (mix lo hi k)
      · exact ih (Nat.le_of_lt h) d
      have t := single (mix lo hi (k+1)) (mix lo hi k) ⟨k,h⟩ (by
        intro j diff
        unfold mix
        by_cases l : j.val<k
        · rw [if_pos l,if_pos (Nat.lt_succ_of_lt l)]
        rw [if_neg l,if_neg (fun g=>diff (Fin.ext (Nat.le_antisymm
          (Nat.le_of_lt_succ g) (Nat.le_of_not_gt l))))])
      refine ⟨mix lo hi (k+1),?_,?_,Nat.le_antisymm (Nat.le_trans t (Nat.lt_of_not_ge d)) c⟩
      · intro i g;unfold mix;split;exact bound i g;exact g
      intro i g;unfold mix at g;split at g;exact g;exact bound i g
  apply step n (Nat.le_refl _)
  rw [count_congr (mix lo hi n) hi (fun i=>if_pos i.isLt)]
  exact b

def Edge (m : Nat) (f : Fin n → Bool) := countOn f=m ∨ countOn f+1=m

theorem hardEdge (p : Policy n) (lo hi : Fin n → Bool) (bound : Below lo hi)
    (a : countOn lo < m) (b : m ≤ countOn hi)
    (ok : ∀ f,Below lo f → Below f hi → Edge m f → (readRow f p=true ↔ m≤countOn f)) :
    countOn hi ≤ countOn lo + height p := by
  induction p generalizing lo hi with
  | stop t =>
    obtain ⟨u,x,y,e⟩ := intermediate lo hi bound (Nat.le_of_lt a) b
    have s : t=true := (ok u x y (Or.inl e)).mpr (Nat.le_of_eq e.symm)
    cases m with
    | zero => exact False.elim (Nat.not_lt_zero _ a)
    | succ m =>
      obtain ⟨v,r,g,w⟩ := intermediate (m:=m) lo hi bound (Nat.le_of_lt_succ a)
        (Nat.le_of_succ_le b)
      have bad := (ok v r g (Or.inr (congrArg Nat.succ w))).mp s
      rw [w] at bad
      exact False.elim (Nat.not_succ_le_self _ bad)
  | ask i no yes il ir =>
    change countOn hi ≤ countOn lo + (max (height no) (height yes) + 1)
    by_cases gap : countOn hi ≤ countOn lo + 1
    · exact Nat.le_trans gap (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)
    by_cases choose : lo i=true ∨ (hi i=true ∧ countOn lo+1<m)
    · let up := put lo i true
      have u : Below lo up := by intro j h;unfold up put;split; rfl; exact h
      have g : Below up hi := by
        intro j h; unfold up put at h
        split at h
        next e => cases e; exact choose.elim (bound _) And.left
        exact bound j h
      have t := single up lo i (fun j e=>if_neg e)
      have z : countOn up<m := by
        rcases choose with c|c
        · have e : countOn up=countOn lo := by
            unfold up put
            exact count_congr _ _ (by intro j;split <;> first | rfl | subst j;exact c.symm)
          rw [e];exact a
        exact Nat.lt_of_le_of_lt t c.2
      have q := ir up hi g z b (by
        intro f x y
        have v := ok f (fun j h=>x j (u j h)) y
        rw [readRow,if_pos (x i (if_pos rfl))] at v;exact v)
      apply Nat.le_trans q
      apply Nat.le_trans (Nat.add_le_add t (both _ _).2)
      rw [Nat.succ_add];exact Nat.le_refl _
    let down := put hi i false
    have d : Below down hi := by intro j h;unfold down put at h;split at h;contradiction; exact h
    have g : Below lo down := by
      intro j h;unfold down put
      split
      next e => cases e; exact False.elim (choose (Or.inl h))
      exact bound j h
    have t := single hi down i (fun j e=>(show down j=hi j from if_neg e).symm)
    have z : m≤countOn down := by
      by_cases v : hi i=true
      · have r := Nat.le_of_not_gt (fun h=>choose (Or.inr ⟨v,h⟩))
        exact Nat.le_trans r (Nat.le_of_succ_le_succ (Nat.le_trans (Nat.lt_of_not_ge gap) t))
      have e : countOn down=countOn hi := by
        unfold down put
        exact count_congr _ _ (by intro j;split <;> first | rfl | subst j;exact (Bool.eq_false_iff.mpr v).symm)
      rw [e]; exact b
    have q := il lo down g a z (by
      intro f x y
      have v := ok f x (fun j h=>d j (y j h))
      have c : ¬f i=true := fun h=>Bool.false_ne_true ((show down i=false from if_pos rfl).symm.trans (y i h))
      rw [readRow,if_neg c] at v; exact v)
    exact Nat.le_trans t (Nat.succ_le_succ (Nat.le_trans q (Nat.add_le_add_left (both ..).1 _)))

#print axioms hardEdge

def selective (lo hi : Fin n → Bool) (m : Nat) : (k : Nat) → k≤n → Nat → Policy n
  | 0,_,u => .stop (decide (m≤u))
  | k+1,h,u =>
    if lo ⟨k,h⟩ then selective lo hi m k (Nat.le_of_lt h) (u+1)
    else if hi ⟨k,h⟩ then .ask ⟨k,h⟩ (selective lo hi m k (Nat.le_of_lt h) u)
      (selective lo hi m k (Nat.le_of_lt h) (u+1))
    else selective lo hi m k (Nat.le_of_lt h) u

theorem selective_ok (lo hi f : Fin n → Bool) (x : Below lo f) (y : Below f hi)
    (m k : Nat) (h : k≤n) (u) :
    stock (bit lo) k h + height (selective lo hi m k h u)=stock (bit hi) k h ∧
    (readRow f (selective lo hi m k h u)=true ↔ m≤u+stock (bit f) k h) := by
  induction k generalizing u with
  | zero => exact ⟨rfl,⟨of_decide_eq_true,decide_eq_true⟩⟩
  | succ k ih =>
    obtain ⟨a,b⟩ := ih (Nat.le_of_lt h) u
    obtain ⟨c,d⟩ := ih (Nat.le_of_lt h) (u+1)
    rw [selective,stock,stock,stock]
    rw [Nat.succ_add] at d
    let i : Fin n := ⟨k,h⟩
    split
    next l =>
      rw [show bit lo i=1 from if_pos l,show bit f i=1 from if_pos (x i l),
        show bit hi i=1 from if_pos (y i (x i l)),Nat.succ_add,c]
      exact ⟨rfl,d⟩
    next l =>
      rw [show bit lo i=0 from if_neg l]
      split
      next t =>
        rw [show bit hi i=1 from if_pos t,height,readRow]
        constructor
        · change _ + ((if _ then _ else _) + 1)=_
          split
          · exact congrArg Nat.succ c
          exact congrArg Nat.succ a
        split
        next g => rw [show bit f i=1 from if_pos g];exact d
        next g => rw [show bit f i=0 from if_neg g];exact b
      next t =>
        rw [show bit hi i=0 from if_neg t,show bit f i=0 from if_neg (fun g=>t (y i g))]
        exact ⟨a,b⟩

#print axioms selective_ok

def Rows (m : Nat) (lo hi : Fin n → Bool) (promise : (Fin n → Bool) → Prop) (p : Policy n) :=
  ∀ f,Below lo f → Below f hi → promise f → (readRow f p=true ↔
    Slack.matchFast (fun _ : Fin m=>2) (donor f)=true)

def price (m : Nat) (lo hi : Fin n → Bool) :=
  if countOn lo<m ∧ m≤countOn hi then countOn hi-countOn lo else 0

theorem count_mono {lo hi : Fin n → Bool} (x : Below lo hi) : countOn lo ≤ countOn hi := by
  have e (k) (h : k≤n) : stock (bit lo) k h ≤ stock (bit hi) k h := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      rw [stock,stock];apply Nat.add_le_add (ih _)
      unfold bit
      split
      next l => rw [if_pos (x _ l)];exact Nat.le_refl _
      exact Nat.zero_le _
  exact e n _

theorem minus_self (a b : Nat) : a+b-b=a := by
  induction b with
  | zero => rfl
  | succ b ih => exact (Nat.succ_sub_succ_eq_sub (a+b) b).trans ih

theorem edge_price (m : Nat) (lo hi : Fin n → Bool) (bound : Below lo hi)
    (promise : (Fin n → Bool) → Prop)
    (keep : ∀ f,Below lo f → Below f hi → Edge m f → promise f) :
    (∀ p,Rows m lo hi promise p → price m lo hi ≤ height p) ∧
    ∃ p,Rows m lo hi promise p ∧ price m lo hi=height p := by
  have link (f : Fin n → Bool) :
      Slack.matchFast (fun _ : Fin m=>2) (donor f)=true ↔ m≤countOn f := by
    rw [Slack.match_exact];exact uniform_iff _ _
  by_cases g : countOn lo<m ∧ m≤countOn hi
  · have val : price m lo hi=countOn hi-countOn lo := if_pos g
    constructor
    · intro p ok
      rw [val]
      have q := hardEdge p lo hi bound g.1 g.2 (fun f x y t=>(ok f x y (keep f x y t)).trans (link f))
      have sub := Nat.sub_le_sub_right q (countOn lo)
      rw [Nat.add_comm (countOn lo) (height p),minus_self] at sub
      exact sub
    refine ⟨selective lo hi m n (Nat.le_refl _) 0,?_,?_⟩
    · intro f x y _
      have q := (selective_ok _ _ f x y m n (Nat.le_refl _) 0).2
      rw [Nat.zero_add] at q;exact q.trans (link f).symm
    have e : countOn lo + height (selective lo hi m n (Nat.le_refl _) 0)=countOn hi :=
      (selective_ok _ _ lo (fun _ h=>h) bound m n (Nat.le_refl _) 0).1
    rw [val,← e,Nat.add_comm (countOn lo),minus_self]
  · have val : price m lo hi=0 := if_neg g
    refine ⟨fun _ _=>Nat.le_trans (Nat.le_of_eq val) (Nat.zero_le _),.stop (decide (m≤countOn lo)),?_,val⟩
    intro f x y _
    apply Iff.trans _ (link f).symm
    exact ⟨fun t=>Nat.le_trans (of_decide_eq_true t) (count_mono x),fun t=>
      decide_eq_true (Nat.le_of_not_gt (fun h=>g ⟨h,Nat.le_trans t (count_mono y)⟩))⟩

#print axioms edge_price
end FreeProofAction.PanelDesign.Adaptive.Memo.Across
