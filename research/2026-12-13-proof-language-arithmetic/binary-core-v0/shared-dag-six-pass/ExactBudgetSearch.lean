import Init

namespace ConcatChain

/-- Values already available, newest first. Leaves 1 and 0 are free. -/
inductive Program : List Nat → Prop where
  | start : Program [1,0]
  | append {steps : List Nat} {x y : Nat} :
      Program steps → x ∈ steps → y ∈ steps → Program ((x+y)::steps)

def keep (n : Nat) (x : Nat) : Bool := decide (x ≤ n)

private theorem mem_pruned {n x : Nat} {xs : List Nat}
    (h : x∈xs) (hx : x≤n) : x∈xs.filter (keep n) :=
  List.mem_filter.mpr ⟨h, decide_eq_true hx⟩

/-- Delete every gate whose output exceeds the target. No required
    argument of an affordable gate can be deleted, since lengths add. -/
theorem prune {xs : List Nat} (p : Program xs) {n : Nat} (hn : 1≤n) :
    Program (xs.filter (keep n)) := by
  induction p with
  | start =>
    have h0 : 0≤n := Nat.zero_le _
    simpa [keep,hn,h0] using Program.start
  | @append steps x y p hx hy ih =>
    by_cases h : x+y≤n
    · have hx' : x≤n := by omega
      have hy' : y≤n := by omega
      simpa [keep,h] using Program.append ih (mem_pruned hx hx') (mem_pruned hy hy')
    · simpa [keep,h] using ih

private theorem lose_one {xs : List Nat} {n z : Nat}
    (h : z ∈ xs) (hgt : n<z) : (xs.filter (keep n)).length < xs.length := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    rcases List.mem_cons.mp h with he | ht
    · cases he
      have hn : ¬ z≤n := by omega
      have hb := List.length_filter_le (p := keep n) (l := as)
      simpa [keep,hn] using Nat.lt_succ_of_le hb
    · have hh := ih ht
      by_cases ha : a≤n
      · simpa [keep,ha] using Nat.succ_lt_succ hh
      · have hh' : (as.filter (keep n)).length < as.length+1 := by omega
        simpa [keep,ha] using hh'

theorem consecutive_prune {xs : List Nat} (q : Program xs)
    {n : Nat} (hn : 1≤n) (h : n∈xs) (h' : n+1∈xs) :
    ∃ ys, Program ys ∧ n∈ys ∧ ys.length < xs.length :=
  ⟨xs.filter (keep n), prune q hn, mem_pruned h (Nat.le_refl _),
    lose_one h' (Nat.lt_succ_self _)⟩

private theorem unit_available {xs : List Nat} (q : Program xs) : 1∈xs := by
  induction q with
  | start => exact List.mem_cons.mpr (Or.inl rfl)
  | append q _ _ ih => exact List.mem_cons.mpr (Or.inr ih)

theorem consecutive_append {xs : List Nat} (q : Program xs) {n : Nat} (h : n∈xs) :
    Program ((n+1)::xs) ∧ n∈((n+1)::xs) ∧ n+1∈((n+1)::xs) :=
  ⟨Program.append q h (unit_available q),
   List.mem_cons.mpr (Or.inr h), List.mem_cons.mpr (Or.inl rfl)⟩

#print axioms prune
#print axioms consecutive_prune
#print axioms consecutive_append
end ConcatChain

namespace ConcatChain

/-- Count only gates: the two distinguished leaves are free. -/
def SingleWithin (n budget : Nat) : Prop :=
  ∃ xs, Program xs ∧ n∈xs ∧ xs.length≤budget+2
def PairWithin (n budget : Nat) : Prop :=
  ∃ xs, Program xs ∧ n∈xs ∧ n+1∈xs ∧ xs.length≤budget+2

private theorem length_floor {xs : List Nat} (p : Program xs) : 2≤xs.length := by
  induction p with
  | start => decide
  | append p _ _ ih => exact Nat.le_succ_of_le ih

theorem consecutive_exact (n k : Nat) (hn : 1≤n) :
    PairWithin n (k+1) ↔ SingleWithin n k := by
  constructor
  · rintro ⟨xs,p,h,h',t⟩
    obtain ⟨ys,p',h'',short⟩ := consecutive_prune p hn h h'
    exact ⟨ys,p',h'',by omega⟩
  · rintro ⟨xs,p,h,t⟩
    obtain ⟨p',h₁,h₂⟩ := consecutive_append p h
    exact ⟨(n+1)::xs,p',h₁,h₂,by simp only [List.length_cons]; omega⟩

theorem positive_pair_not_free (n : Nat) (hn : 1≤n) : ¬ PairWithin n 0 := by
  rintro ⟨xs,p,h,h',t⟩
  cases p with
  | start =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    omega
  | @append xs x y p hx hy =>
    have b := length_floor p
    simp only [List.length_cons] at t
    omega

theorem zero_pair_free : PairWithin 0 0 :=
  ⟨[1,0], Program.start, by decide, by decide, by decide⟩

#print axioms consecutive_exact
#print axioms positive_pair_not_free
#print axioms zero_pair_free
end ConcatChain

namespace ConcatChain

def extend (xs : List Nat) : List (List Nat) :=
  xs.flatMap (fun a => xs.map (fun b => (a+b)::xs))

/-- All semantically distinct snapshots are covered; duplicates are
    allowed, and unused budget can be skipped. -/
def allWithin : Nat → List (List Nat)
  | 0 => [[1,0]]
  | k+1 => allWithin k ++ (allWithin k).flatMap extend

theorem length_minimum {xs : List Nat} (h : Program xs) : 2≤xs.length := by
  induction h with
  | start => decide
  | append _ _ _ ih => simpa only [List.length_cons] using Nat.le_succ_of_le ih

theorem cover_snapshot (k : Nat) {xs : List Nat} (h : Program xs)
    (budget : xs.length≤k+2) : xs ∈ allWithin k := by
  induction k generalizing xs with
  | zero =>
    cases h with
    | start => simp [allWithin]
    | @append ys a b p ha hb =>
      have hm := length_minimum p
      simp only [List.length_cons] at budget
      omega
  | succ k ih =>
    cases h with
    | start =>
      exact List.mem_append.mpr (Or.inl (ih Program.start (by simp)))
    | @append ys a b p ha hb =>
      have hb' : ys.length≤k+2 := by simp only [List.length_cons] at budget; omega
      apply List.mem_append.mpr
      apply Or.inr
      apply List.mem_flatMap.mpr
      refine ⟨ys,ih p hb',?_⟩
      apply List.mem_flatMap.mpr
      exact ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem snapshots_sound (k : Nat) {xs : List Nat} (h : xs∈allWithin k) :
    Program xs ∧ xs.length≤k+2 := by
  induction k generalizing xs with
  | zero =>
    simp [allWithin] at h
    subst xs
    exact ⟨Program.start,by decide⟩
  | succ k ih =>
    rcases List.mem_append.mp h with hold | new
    · have ⟨p,b⟩ := ih hold
      exact ⟨p,by omega⟩
    · obtain ⟨ys,hy,hs⟩ := List.mem_flatMap.mp new
      obtain ⟨a,ha,he⟩ := List.mem_flatMap.mp hs
      obtain ⟨b,hb,heq⟩ := List.mem_map.mp he
      subst xs
      have ⟨p,bd⟩ := ih hy
      exact ⟨Program.append p ha hb,by simp only [List.length_cons]; omega⟩

theorem single_exact_search (n k : Nat) :
    SingleWithin n k ↔ ∃ xs, xs∈allWithin k ∧ n∈xs := by
  constructor
  · rintro ⟨xs,p,h,b⟩
    exact ⟨xs,cover_snapshot k p b,h⟩
  · rintro ⟨xs,mem,h⟩
    have ⟨p,b⟩ := snapshots_sound k mem
    exact ⟨xs,p,h,b⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem seven_no_three : ¬ SingleWithin 7 3 := by
  intro h
  obtain ⟨xs,hs,hn⟩ := (single_exact_search 7 3).mp h
  have refutation :
      (allWithin 3).all (fun ys => !ys.contains 7) = true := by decide
  have d := List.all_eq_true.mp refutation xs hs
  simp [List.contains_iff_mem,hn] at d

theorem seven_with_four : SingleWithin 7 4 := by
  have p₀ : Program [1,0] := .start
  have p₁ : Program [2,1,0] := Program.append (x:=1) (y:=1) p₀ (by decide) (by decide)
  have p₂ : Program [3,2,1,0] := Program.append (x:=2) (y:=1) p₁ (by decide) (by decide)
  have p₃ : Program [6,3,2,1,0] := Program.append (x:=3) (y:=3) p₂ (by decide) (by decide)
  have p₄ : Program [7,6,3,2,1,0] := Program.append (x:=6) (y:=1) p₃ (by decide) (by decide)
  exact ⟨_,p₄,by decide,by decide⟩

theorem pair_seven_eight_exact : PairWithin 7 5 ∧ ¬ PairWithin 7 4 :=
  ⟨(consecutive_exact 7 4 (by decide)).mpr seven_with_four,
   fun small => seven_no_three ((consecutive_exact 7 3 (by decide)).mp small)⟩

#print axioms single_exact_search
#print axioms seven_no_three
#print axioms seven_with_four
#print axioms pair_seven_eight_exact
end ConcatChain
