import PowerTotals
set_option autoImplicit false
namespace FreeProofAction.PanelDesign.Adaptive.Memo.Across
variable {n : Nat}

def band (n k : Nat) : Fin n → Bool := fun i=>decide (i.val<k)

theorem band_count (k : Nat) (b : k≤n) : countOn (band n k)=k := by
  have step (j : Nat) (e : j≤n) :
      stock (bit (band n k)) j e = if j<k then j else k := by
    induction j with
    | zero =>
      split
      · rfl
      next g => exact (Nat.eq_zero_of_le_zero (Nat.le_of_not_gt g)).symm
    | succ j ih =>
      rw [stock,ih]
      by_cases g : j<k
      · rw [if_pos g,show bit (band n k) ⟨j,e⟩=1 from if_pos (decide_eq_true g)]
        split
        · rfl
        next l => exact Nat.le_antisymm g (Nat.le_of_not_gt l)
      rw [if_neg g,show bit (band n k) ⟨j,e⟩=0 from if_neg (fun t=>g (of_decide_eq_true t)),
        if_neg (fun l=>g (Nat.lt_of_succ_lt l))];rfl
  exact (step n _).trans (if_neg (Nat.not_lt_of_ge b))

/-- No sorting inside either side: the one pivot is a lower bound on the left
and an upper bound on the right. -/
def Pivot (i : Fin n) (f : Fin n → Bool) :=
  (∀ j : Fin n,j.val≤i.val → f i=true → f j=true) ∧
  (∀ j : Fin n,i.val≤j.val → f j=true → f i=true)

theorem band_pivot (i : Fin n) (k : Nat) : Pivot i (band n k) := by
  constructor
  · intro j l g; exact decide_eq_true (Nat.lt_of_le_of_lt l (of_decide_eq_true g))
  intro j l g; exact decide_eq_true (Nat.lt_of_le_of_lt l (of_decide_eq_true g))

theorem pivot_exact (i : Fin n) (f : Fin n → Bool) (p : Pivot i f) :
    f i=true ↔ i.val+1≤countOn f := by
  constructor
  · intro s
    have sub : Below (band n (i.val+1)) f := fun j h=>
      p.1 j (Nat.le_of_lt_succ (of_decide_eq_true h)) s
    exact Nat.le_trans (Nat.le_of_eq (band_count _ i.isLt).symm) (count_mono sub)
  intro t
  by_cases s : f i=true
  · exact s
  have sub : Below f (band n i.val) := fun j h=>decide_eq_true
    (Nat.lt_of_not_ge (fun l=>s (p.2 j l h)))
  exact False.elim (Nat.not_succ_le_self _ (Nat.le_trans t
    (Nat.le_trans (count_mono sub) (Nat.le_of_eq (band_count _ (Nat.le_of_lt i.isLt))))))

#print axioms band_count
#print axioms band_pivot
#print axioms pivot_exact

def Positional (i : Fin n) (P : (Fin n → Bool) → Prop) (p : Policy n) :=
  Rows (i.val+1) (fun _=>false) (fun _=>true) P p

theorem necessary_pivot (i : Fin n) (P : (Fin n → Bool) → Prop)
    (keep : ∀ k,k≤n → P (band n k)) (p : Policy n) (ok : Positional i P p)
    (cheap : height p ≤ 1) :
    p=.ask i (.stop false) (.stop true) := by
  have profile (k) (l : k≤n) : readRow (band n k) p=true ↔ i.val+1≤k := by
    have t := ok _ (fun _ h=>nomatch h) (fun _ _=>rfl) (keep k l)
    rw [Slack.match_exact] at t
    have e := uniform_iff (i.val+1) (band n k)
    rw [band_count k l] at e
    exact t.trans e
  have low : ¬readRow (band n i.val) p=true := fun h=>
    Nat.not_succ_le_self _ ((profile i.val (Nat.le_of_lt i.isLt)).mp h)
  have high := (profile _ i.isLt).mpr (Nat.le_refl _)
  have leaf (q : Policy n) (t : height q≤0) : ∃ b,q=.stop b := by
    cases q with
    | stop b => exact ⟨b,rfl⟩
    | ask i x y => exact False.elim (Nat.not_succ_le_zero _ t)
  cases p with
  | stop b => exact False.elim (low high)
  | ask j no yes =>
    rw [height] at cheap
    have d := Nat.le_of_succ_le_succ cheap
    obtain ⟨a,rfl⟩ := leaf no (Nat.le_trans (both ..).1 d)
    obtain ⟨b,rfl⟩ := leaf yes (Nat.le_trans (both ..).2 d)
    rw [readRow] at low high
    by_cases l : j.val<i.val
    · rw [if_pos (show band n i.val j=true from decide_eq_true l)] at low
      rw [if_pos (show band n (i.val+1) j=true from decide_eq_true (Nat.lt_succ_of_lt l))] at high
      exact False.elim (low high)
    rw [if_neg (show ¬band n i.val j=true from fun t=>l (of_decide_eq_true t))] at low
    by_cases r : j.val<i.val+1
    · rw [if_pos (show band n (i.val+1) j=true from decide_eq_true r)] at high
      have first : a=false := Bool.eq_false_iff.mpr low
      have second : b=true := high
      rw [first,second,show j=i from Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ r) (Nat.le_of_not_gt l))]
    rw [if_neg (show ¬band n (i.val+1) j=true from fun t=>r (of_decide_eq_true t))] at high
    exact False.elim (low high)
#print axioms necessary_pivot

/-- Same set of possible totals as unrestricted donors, but a single read is optimal. -/
theorem position_price (i : Fin n) (P : (Fin n → Bool) → Prop)
    (keep : ∀ k,k≤n → P (band n k)) (limit : ∀ f,P f → Pivot i f)
    (ws : List Nat) (h : Nat) :
    (∀ k,k≤n → ∃ f,P f ∧ countOn f=k) ∧
    ((∃ p,Scheduled ws h p ∧ Positional i P p) ↔ 1≤capacity ws ∧ 1≤h) ∧
    ((∃ p : Policy n,Scheduled ws h p ∧ Decides (i.val+1) p) ↔ n≤capacity ws ∧ n≤h) := by
  refine ⟨fun k l=>⟨band n k,keep k l,band_count _ l⟩,?_,?_⟩
  · constructor
    · rintro ⟨p,s,ok⟩
      have low : 1≤height p := by
        by_cases cheap : height p≤1
        · rw [necessary_pivot i P keep p ok cheap]
          exact Nat.le_refl _
        exact Nat.le_of_not_ge cheap
      exact ⟨Nat.le_trans low (scheduled_bound s).1,Nat.le_trans low (scheduled_bound s).2⟩
    rintro ⟨space,room⟩
    refine ⟨_,pack_plan [i] ws h space room (fun bs=>decide (1≤tally bs)),?_⟩
    intro f _ _ pr
    rw [block_read,Slack.match_exact]
    apply Iff.trans _ (uniform_iff _ _).symm
    apply Iff.trans _ (pivot_exact i f (limit f pr))
    rw [List.map_cons]
    cases f i
    · exact ⟨(fun t=>nomatch t),(fun t=>nomatch t)⟩
    exact ⟨fun _=>rfl,fun _=>rfl⟩
  have t := batch_price (i.val+1) (fun _ : Fin n=>false) (fun _=>true)
    (fun _ _=>rfl) (fun _=>True) (fun _ _ _ _=>True.intro) ws h
  have a : countOn (fun _ : Fin n=>false) = 0 :=
    (count_congr _ (band n 0) (fun j=>(decide_eq_false (Nat.not_lt_zero j.val)).symm)).trans
      (band_count _ (Nat.zero_le n))
  have b : countOn (fun _ : Fin n=>true) = n :=
    (count_congr _ (band n n) (fun j=>(decide_eq_true j.isLt).symm)).trans (band_count _ (Nat.le_refl n))
  unfold price at t
  rw [a,b,if_pos (show 0<i.val+1 ∧ i.val+1≤n from ⟨Nat.zero_lt_succ _,i.isLt⟩),Nat.sub_zero] at t
  constructor
  · rintro ⟨p,s,ok⟩
    exact t.mp ⟨p,s,fun f _ _ _=>ok f⟩
  intro l
  obtain ⟨p,s,ok⟩ := t.mpr l
  exact ⟨p,s,fun f=>ok f (fun _ h=>nomatch h) (fun _ _=>rfl) True.intro⟩
#print axioms position_price
end FreeProofAction.PanelDesign.Adaptive.Memo.Across
