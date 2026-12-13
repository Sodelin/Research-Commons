import Init

namespace FiniteProofActions

def run {A : Type} (f : A → A) (x : A) : Nat → A
  | 0 => x
  | n+1 => f (run f x n)

def Obs (M n m : Nat) : Prop :=
  ∀ (f : Fin M → Fin M) (x : Fin M), run f x n = run f x m

private theorem erase_one {A : Type} [BEq A] [LawfulBEq A]
    (a : A) (l : List A) (h : a ∈ l) : (l.erase a).length+1 = l.length := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    by_cases hb : b == a
    · have he : b=a := eq_of_beq hb
      subst b
      rw [List.erase_cons_head]
      rfl
    · have he : b≠a := fun E => hb (E.symm ▸ beq_self_eq_true b)
      have ht : a ∈ l := (List.mem_cons.mp h).resolve_left (Ne.symm he)
      rw [List.erase_cons_tail hb]
      simp only [List.length_cons]
      have e := ih ht
      omega

private theorem erase_keeps_other {A : Type} [BEq A] [LawfulBEq A]
    (a x : A) (l : List A) (hne : x≠a) (h : x ∈ l) : x ∈ l.erase a := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    by_cases hb : b == a
    · have he : b=a := eq_of_beq hb
      subst b
      rw [List.erase_cons_head]
      exact (List.mem_cons.mp h).resolve_left hne
    · rw [List.erase_cons_tail hb]
      rcases List.mem_cons.mp h with e | h
      · exact List.mem_cons.mpr (Or.inl e)
      · exact List.mem_cons.mpr (Or.inr (ih h))

private theorem finite_roster_bound {A : Type} [BEq A] [LawfulBEq A]
    (f : Nat → A) (n : Nat) (l : List A)
    (hs : ∀ i j, i < j → j < n → f i ≠ f j)
    (hm : ∀ i, i < n → f i ∈ l) :
    n ≤ l.length := by
  induction n generalizing l with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hex := hm n (Nat.lt_succ_self n)
    have len := erase_one (f n) l hex
    have h := ih (l.erase (f n))
      (fun i j hij hj => hs i j hij (by omega))
      (fun i hi => erase_keeps_other (f n) (f i) l (hs i n hi (Nat.lt_succ_self n)) (hm i (by omega)))
    omega

private theorem mem_carrier {M : Nat} (i : Fin M) : i ∈ List.finRange M := by
  apply List.mem_iff_getElem.mpr
  refine ⟨i.val, (by simp), ?_⟩
  apply Fin.ext
  simp

theorem collision (M : Nat) (f : Nat → Fin M) :
    ∃ a b : Nat, a < b ∧ b ≤ M ∧ f a = f b := by
  let l := List.finRange (M+1)
  let test := fun (i j : Fin (M+1)) => decide (i.val < j.val ∧ f i.val = f j.val)
  cases h : l.any (fun i => l.any (test i)) with
  | true =>
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
    obtain ⟨j,_,hj⟩ := List.any_eq_true.mp hi
    have E := of_decide_eq_true hj
    exact ⟨i.val,j.val,E.1,Nat.le_of_lt_succ j.isLt,E.2⟩
  | false =>
    have hsep : ∀ i j, i < j → j < M+1 → f i ≠ f j := by
      intro i j hij hj heq
      let ix : Fin (M+1) := ⟨i,by omega⟩
      let jx : Fin (M+1) := ⟨j,hj⟩
      have T : l.any (fun i => l.any (test i)) = true := List.any_eq_true.mpr
        ⟨ix, mem_carrier ix, List.any_eq_true.mpr
           ⟨jx, mem_carrier jx, decide_eq_true ⟨hij,heq⟩⟩⟩
      rw [h] at T
      cases T
    have hlen := finite_roster_bound f (M+1) (List.finRange M) hsep (fun i _ => mem_carrier (f i))
    rw [List.length_finRange] at hlen
    exact False.elim (Nat.not_succ_le_self M hlen)

private theorem replay {A : Type} (f : A → A) (x : A) (a b : Nat)
    (h : run f x a = run f x b) (k : Nat) :
    run f x (a+k) = run f x (b+k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact congrArg f ih

private theorem lasso {A : Type} (f : A → A) (x : A) (a b r : Nat)
    (hab : a < b) (hr : a ≤ r) (h : run f x a = run f x b) :
    run f x r = run f x (r+(b-a)) := by
  have e := replay f x a b h (r-a)
  have L : a+(r-a)=r := by omega
  have R : b+(r-a)=r+(b-a) := by omega
  rw [L,R] at e
  exact e

private theorem lasso_mul {A : Type} (f : A → A) (x : A) (a b r : Nat)
    (hab : a < b) (hr : a ≤ r) (h : run f x a = run f x b) (k : Nat) :
    run f x r = run f x (r+(b-a)*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ih.trans (lasso f x a b (r+(b-a)*k) hab (by omega) h)

def clockLCM : Nat → Nat
  | 0 => 1
  | n+1 => Nat.lcm (clockLCM n) (n+1)

theorem common_iff (M z : Nat) :
    clockLCM M ∣ z ↔ ∀ d, 0 < d → d ≤ M → d ∣ z := by
  induction M with
  | zero =>
    constructor
    · intro _ d hd hle; omega
    · intro _; exact Nat.one_dvd _
  | succ M ih =>
    constructor
    · intro h d hd hle
      by_cases hM : d ≤ M
      · exact (ih.mp (Nat.dvd_trans (Nat.dvd_lcm_left _ _) h)) d hd hM
      · have e : d=M+1 := by omega
        subst d
        exact Nat.dvd_trans (Nat.dvd_lcm_right _ _) h
    · intro h
      exact Nat.lcm_dvd (ih.mpr (fun d hd hdM => h d hd (by omega)))
        (h (M+1) (by omega) (by omega))

def chain {M : Nat} (hM : 0 < M) (a : Fin M) : Fin M :=
  ⟨min (a.val+1) (M-1), by omega⟩

def cycle {M d : Nat} (hd : 0 < d) (hle : d ≤ M) (a : Fin M) : Fin M :=
  ⟨(a.val+1)%d, Nat.lt_of_lt_of_le (Nat.mod_lt _ hd) hle⟩

def seed {M : Nat} (hM : 0 < M) : Fin M := ⟨0,hM⟩

theorem chain_runs {M : Nat} (hM : 0 < M) (n : Nat) :
    (run (chain hM) (seed hM) n).val = min n (M-1) := by
  induction n with
  | zero => simp [run, seed]
  | succ n ih =>
    change min ((run (chain hM) (seed hM) n).val+1) (M-1) = _
    rw [ih]
    omega

theorem cycle_runs {M d : Nat} (hd : 0 < d) (hle : d ≤ M) (n : Nat) :
    (run (cycle hd hle) (seed (Nat.lt_of_lt_of_le hd hle)) n).val = n%d := by
  induction n with
  | zero => simp [run, seed]
  | succ n ih =>
    change (((run (cycle hd hle) (seed (Nat.lt_of_lt_of_le hd hle)) n).val)+1)%d = _
    rw [ih,Nat.mod_add_mod]

private theorem dvd_gap {d n m : Nat} (h : n ≤ m) (e : n%d=m%d) : d ∣ m-n := by
  by_cases hd : d=0
  · subst d
    simp at e
    simp [e]
  have hd' : 0 < d := by omega
  have hq : n/d ≤ m/d := (Nat.le_div_iff_mul_le hd').mpr (Nat.le_trans (Nat.div_mul_le_self _ _) h)
  let k := m/d-n/d
  have add : n/d+k=m/d := by dsimp [k]; omega
  have prod : d*(n/d)+d*k=d*(m/d) := by rw [← Nat.mul_add, add]
  refine ⟨k, ?_⟩
  have hn := Nat.mod_add_div n d
  have hm := Nat.mod_add_div m d
  omega

/-- Ordered exact classification; swapping the input names handles the reverse order. -/
theorem finite_obs_iff {M n m : Nat} (hM : 0 < M) (hnm : n ≤ m) :
    Obs M n m ↔ n=m ∨ (M-1 ≤ n ∧ clockLCM M ∣ m-n) := by
  constructor
  · intro h
    by_cases heq : n=m
    · exact Or.inl heq
    · right
      constructor
      · have E := congrArg Fin.val (h (chain hM) (seed hM))
        rw [chain_runs,chain_runs] at E
        omega
      · apply (common_iff M (m-n)).mpr
        intro d hd hle
        have E := congrArg Fin.val (h (cycle hd hle) (seed (Nat.lt_of_lt_of_le hd hle)))
        rw [cycle_runs,cycle_runs] at E
        exact dvd_gap hnm E
  · intro h f x
    cases h with
    | inl heq => rw [heq]
    | inr h =>
      obtain ⟨a,b,hab,hb,heq⟩ := collision M (run f x)
      have ha : a ≤ n := by omega
      have hd : 0 < b-a := by omega
      have hdM : b-a ≤ M := by omega
      obtain ⟨k,hk⟩ := (common_iff M (m-n)).mp h.2 (b-a) hd hdM
      have E : n+(b-a)*k=m := by omega
      rw [← E]
      exact lasso_mul f x a b n hab ha heq k

#print axioms collision
#print axioms common_iff
#print axioms chain_runs
#print axioms cycle_runs
#print axioms finite_obs_iff
end FiniteProofActions
