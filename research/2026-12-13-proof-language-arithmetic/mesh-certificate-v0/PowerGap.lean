import PowerBatch
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across
variable {n m a b : Nat}

theorem hardGap (p : Policy n) (lo hi : Fin n → Bool) (bound : Below lo hi)
    (low : countOn lo ≤ a) (high : b ≤ countOn hi)
    (ok : ∀ f,Below lo f → Below f hi → 
      (countOn f=a → ¬readRow f p=true) ∧ (countOn f=b → readRow f p=true))
    (gap : a < b) :
    countOn hi+a+1 ≤ countOn lo+b+height p := by
  induction p generalizing lo hi with
  | stop t =>
    obtain ⟨u,x,y,e⟩ := intermediate lo hi bound (Nat.le_trans low (Nat.le_of_lt gap)) high
    obtain ⟨v,r,g,w⟩ := intermediate lo hi bound low (Nat.le_trans (Nat.le_of_lt gap) high)
    have s : t=true := (ok u x y).2 e
    exact False.elim ((ok v r g).1 w s)
  | ask i no yes il ir =>
    change countOn hi+a+1 ≤ countOn lo+b+(max (height no) (height yes) + 1)
    by_cases tight : a ≤ countOn lo ∧ countOn hi ≤ b
    · apply Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add tight.2 tight.1))
      rw [Nat.add_comm b]
      exact Nat.succ_le_succ (Nat.le_add_right ..)
    by_cases choose : lo i=true ∨ (hi i=true ∧ countOn lo<a)
    · let up := put lo i true
      have u : Below lo up := by intro j h;unfold up put;split; rfl; exact h
      have g : Below up hi := by
        intro j h; unfold up put at h
        split at h
        next e => cases e; exact choose.elim (bound _) And.left
        exact bound j h
      have t := single up lo i (fun j e=>if_neg e)
      have z : countOn up≤a := by
        rcases choose with c|c
        · have e : countOn up=countOn lo := by
            unfold up put
            exact count_congr _ _ (by intro j;split <;> first | rfl | subst j;exact c.symm)
          rw [e];exact low
        exact Nat.le_trans t c.2
      have q := ir up hi g z high (by
        intro f x y
        have v := ok f (fun j h=>x j (u j h)) y
        rw [readRow,if_pos (x i (if_pos rfl))] at v;exact v)
      apply Nat.le_trans q
      apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add t (Nat.le_refl b)) (both _ _).2)
      rw [Nat.succ_add,Nat.succ_add];exact Nat.le_refl _
    let down := put hi i false
    have d : Below down hi := by intro j h;unfold down put at h;split at h;contradiction; exact h
    have g : Below lo down := by
      intro j h;unfold down put
      split
      next e => cases e; exact False.elim (choose (Or.inl h))
      exact bound j h
    have t := single hi down i (fun j e=>(show down j=hi j from if_neg e).symm)
    have z : b≤countOn down := by
      by_cases v : hi i=true
      · have r := Nat.le_of_not_gt (fun h=>choose (Or.inr ⟨v,h⟩))
        exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.lt_of_not_ge (fun l=>tight ⟨r,l⟩)) t)
      have e : countOn down=countOn hi := by
        unfold down put
        exact count_congr _ _ (by intro j;split <;> first | rfl | subst j;exact (Bool.eq_false_iff.mpr v).symm)
      rw [e]; exact high
    have q := il lo down g low z (by
      intro f x y
      have v := ok f x (fun j h=>d j (y j h))
      have c : ¬f i=true := fun h=>Bool.false_ne_true ((show down i=false from if_pos rfl).symm.trans (y i h))
      rw [readRow,if_neg c] at v; exact v)
    apply Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add t (Nat.le_refl a)))
    rw [Nat.succ_add]
    exact Nat.succ_le_succ (Nat.le_trans q (Nat.add_le_add_left (both ..).1 _))
#print axioms hardGap

theorem omitted (f : Fin n → Bool) (xs ys : List (Fin n)) :
    tally (xs.map f) ≤ tally ((xs++ys).map f) ∧
    tally ((xs++ys).map f) ≤ tally (xs.map f)+ys.length := by
  induction xs with
  | nil =>
    refine ⟨Nat.zero_le _,?_⟩
    change tally (ys.map f) ≤ 0+ys.length
    rw [Nat.zero_add]
    induction ys with
    | nil => exact Nat.le_refl _
    | cons i ys ih =>
      rw [List.map_cons,tally,List.length_cons]
      split
      · exact Nat.succ_le_succ ih
      exact Nat.le_succ_of_le ih
  | cons i xs ih =>
    rw [List.cons_append,List.map_cons,List.map_cons,tally,tally]
    split
    · rw [Nat.succ_add]; exact ⟨Nat.succ_le_succ ih.1,Nat.succ_le_succ ih.2⟩
    exact ih

private theorem stripLast {x y z : Nat} (h : x+z≤y+z) : x≤y := by
  induction z with
  | zero => exact h
  | succ z ih => exact ih (Nat.le_of_succ_le_succ h)

private theorem stripFirst {x y z : Nat} (h : z+x≤z+y) : x≤y := by
  rw [Nat.add_comm z x,Nat.add_comm z y] at h
  exact stripLast h

theorem gapped (m a b : Nat) (lo hi : Fin n → Bool) (bound : Below lo hi)
    (low : countOn lo ≤ a) (left : a<m) (right : m≤b) (high : b≤countOn hi)
    (promise : (Fin n → Bool) → Prop)
    (keep : ∀ f,Below lo f → Below f hi → countOn f=a ∨ countOn f=b → promise f)
    (avoid : ∀ f,Below lo f → Below f hi → promise f → countOn f≤a ∨ b≤countOn f)
    (ws : List Nat) (h : Nat) :
    (∃ p,Scheduled ws h p ∧ Rows m lo hi promise p) ↔
      countOn hi+a+1 ≤ countOn lo+b+capacity ws ∧ countOn hi+a+1 ≤ countOn lo+b+h := by
  have gap : a<b := Nat.lt_of_lt_of_le left right
  constructor
  · rintro ⟨p,s,g⟩
    have t := hardGap p lo hi bound low high (by
      intro f x y
      have link (v : countOn f=a ∨ countOn f=b) : readRow f p=true ↔ m≤countOn f := by
        have r := g f x y (keep f x y v)
        rw [Slack.match_exact] at r
        exact r.trans (uniform_iff _ _)
      constructor
      · intro eq w
        exact Nat.not_le_of_lt left (Nat.le_trans ((link (Or.inl eq)).mp w) (Nat.le_of_eq eq))
      intro eq
      apply (link (Or.inr eq)).mpr
      rw [eq];exact right) gap
    exact ⟨Nat.le_trans t (Nat.add_le_add_left (scheduled_bound s).1 _),
      Nat.le_trans t (Nat.add_le_add_left (scheduled_bound s).2 _)⟩
  rintro ⟨space,room⟩
  let xs := plan lo hi n (Nat.le_refl _)
  have e : countOn lo+xs.length=countOn hi :=
    (plan_exact _ _ lo (fun _ h=>h) bound n (Nat.le_refl _)).1
  let d := b-(a+1)
  have dg : d+(a+1)=b := diff_plus gap
  have fit (w : Nat) (ok : countOn hi+a+1 ≤ countOn lo+b+w) : xs.length ≤ w+d := by
    rw [← e,← dg,Nat.add_assoc (countOn lo) xs.length a,Nat.add_assoc (countOn lo),
      Nat.add_assoc (countOn lo)] at ok
    have t := stripFirst ok
    rw [Nat.add_assoc xs.length,Nat.add_comm _ w,← Nat.add_assoc w] at t
    exact stripLast t
  obtain ⟨ys,zs,split,lim,hide⟩ := pack xs (min (capacity ws) h) d (by
    change xs.length ≤ (if _ then _ else _) + d
    split
    · exact fit _ space
    exact fit _ room)
  have limits : ys.length≤capacity ws ∧ ys.length≤h := by
    change ys.length ≤ (if capacity ws ≤ h then _ else _) at lim
    split at lim
    next s => exact ⟨lim,Nat.le_trans lim s⟩
    next s => exact ⟨Nat.le_trans lim (Nat.le_of_not_ge s),lim⟩
  refine ⟨_,pack_plan ys ws h limits.1 limits.2 (fun bs=>decide (a<countOn lo+tally bs)),?_⟩
  intro f x y pr
  rw [block_read,Slack.match_exact]
  apply Iff.trans _ (uniform_iff _ _).symm
  have t : countOn lo+tally (xs.map f)=countOn f := (plan_exact _ _ _ x y _ _).2
  rw [split] at t
  obtain ⟨floor,ceil⟩ := omitted f ys zs
  constructor
  · intro s
    rcases avoid f x y pr with l|r
    · have q : a<countOn lo+tally (ys.map f) := of_decide_eq_true s
      rw [← t] at l
      exact False.elim (Nat.not_le_of_lt q (Nat.le_trans (Nat.add_le_add_left floor _) l))
    exact Nat.le_trans right r
  intro s
  apply decide_eq_true
  have r : b≤countOn f := (avoid f x y pr).elim
    (fun l=>False.elim (Nat.not_le_of_lt left (Nat.le_trans s l))) id
  rw [← t,← dg,Nat.add_comm d] at r
  have u := Nat.le_trans r (Nat.add_le_add_left
    (Nat.le_trans ceil (Nat.add_le_add_left hide _)) (countOn lo))
  rw [← Nat.add_assoc (countOn lo)] at u
  exact stripLast u
#print axioms omitted
#print axioms gapped
end FreeProofAction.PanelDesign.Adaptive.Memo.Across
