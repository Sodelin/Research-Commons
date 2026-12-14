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
