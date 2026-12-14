import Init

namespace DirectConcatBudgetCore

/-- Free leaves zero and unit; every non-leaf gate adds two available lengths. -/
inductive Program : List Nat → Prop where
  | start : Program [1,0]
  | append {xs : List Nat} {a b : Nat} :
      Program xs → a∈xs → b∈xs → Program ((a+b)::xs)

def keep (n x : Nat) : Bool := decide (x≤n)

def skip_pred {n a : Nat} (h : ¬ a≤n) : ¬ keep n a = true :=
  fun t => h (of_decide_eq_true t)

/-- Membership is transported by its constructors, not the imported iff. -/
def add_mem : {xs : List Nat} → {n a : Nat} → a∈xs → a≤n →
    a∈xs.filter (keep n)
  | _, n, a, .head as, h =>
    let e : List.filter (keep n) (a::as) = a::List.filter (keep n) as :=
      List.filter_cons_of_pos (decide_eq_true h)
    e.symm ▸ List.Mem.head _
  | _, n, _, .tail b t, h =>
    let t' := add_mem t h
    if hb : b≤n then
      (List.filter_cons_of_pos (p := keep n) (decide_eq_true hb)).symm ▸
        List.Mem.tail b t'
    else
      (List.filter_cons_of_neg (p := keep n) (skip_pred hb)).symm ▸ t'

/-- Filtering can only shorten a list, by local structural recursion. -/
def filter_le (n : Nat) : (xs : List Nat) → (xs.filter (keep n)).length≤xs.length
  | [] => Nat.le_refl 0
  | a::as =>
    let h := filter_le n as
    if ha : a≤n then
      (List.filter_cons_of_pos (p := keep n) (a := a) (l := as)
        (decide_eq_true ha)).symm ▸ Nat.succ_le_succ h
    else
      (List.filter_cons_of_neg (p := keep n) (a := a) (l := as)
        (skip_pred ha)).symm ▸ Nat.le_succ_of_le h

/-- A term checker can replay pruning without a meta-level arithmetic tactic. -/
def prune : {xs : List Nat} → Program xs → {n : Nat} → 1≤n →
    Program (xs.filter (keep n))
  | _, .start, n, hn =>
    let e0 : List.filter (keep n) [0] = [0] :=
      List.filter_cons_of_pos (decide_eq_true (Nat.zero_le n))
    let e1 : List.filter (keep n) [1,0] = [1,0] :=
      (List.filter_cons_of_pos (p := keep n) (a := 1) (l := [0]) (decide_eq_true hn)).trans (congrArg (List.cons 1) e0)
    e1.symm ▸ Program.start
  | _, @Program.append xs a b p ha hb, n, hn =>
    let sub := prune p hn
    if h : a+b≤n then
      let e : List.filter (keep n) ((a+b)::xs) = (a+b)::List.filter (keep n) xs :=
        List.filter_cons_of_pos (decide_eq_true h)
      e.symm ▸ Program.append sub
        (add_mem ha (Nat.le_trans (Nat.le_add_right a b) h))
        (add_mem hb (Nat.le_trans (Nat.le_add_left b a) h))
    else
      let e : List.filter (keep n) ((a+b)::xs) = List.filter (keep n) xs :=
        List.filter_cons_of_neg (skip_pred h)
      e.symm ▸ sub

def loses_gate : {xs : List Nat} → {n z : Nat} → z∈xs → n<z →
    (xs.filter (keep n)).length < xs.length
  | _, n, z, .head as, hgt =>
    let e : List.filter (keep n) (z::as) = List.filter (keep n) as :=
      List.filter_cons_of_neg (skip_pred (Nat.not_le_of_gt hgt))
    e.symm ▸ Nat.lt_succ_of_le (filter_le n as)
  | _, n, _, @List.Mem.tail _ _ a as ht, hgt =>
    let shorter := loses_gate ht hgt
    if ha : a≤n then
      let e : List.filter (keep n) (a::as) = a::List.filter (keep n) as :=
        List.filter_cons_of_pos (decide_eq_true ha)
      e.symm ▸ Nat.succ_lt_succ shorter
    else
      let e : List.filter (keep n) (a::as) = List.filter (keep n) as :=
        List.filter_cons_of_neg (skip_pred ha)
      e.symm ▸ Nat.lt_trans shorter (Nat.lt_succ_self _)

def unit_mem : {xs : List Nat} → Program xs → 1∈xs
  | _, .start => List.Mem.head [0]
  | _, .append p _ _ => List.Mem.tail _ (unit_mem p)

def SingleWithin (n k : Nat) : Prop :=
  ∃ xs, Program xs ∧ n∈xs ∧ xs.length≤k+2
def PairWithin (n k : Nat) : Prop :=
  ∃ xs, Program xs ∧ n∈xs ∧ n+1∈xs ∧ xs.length≤k+2

/-- Both directions, explicit proof terms all the way to the list and Nat
    interfaces; notably no invocation of the previous tactic-based theorem. -/
theorem budget_exact (n k : Nat) (hn : 1≤n) :
    PairWithin n (k+1) ↔ SingleWithin n k :=
  ⟨fun ⟨xs,p,h,h',lim⟩ =>
      ⟨xs.filter (keep n), prune p hn, add_mem h (Nat.le_refl _),
        Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (loses_gate h' (Nat.lt_succ_self n)) lim)⟩,
   fun ⟨xs,p,h,lim⟩ =>
      ⟨(n+1)::xs, Program.append p h (unit_mem p),
        List.Mem.tail (n+1) h, List.Mem.head xs,
        Nat.succ_le_succ lim⟩⟩

#print axioms prune
#print axioms loses_gate
#print axioms unit_mem
#print axioms budget_exact

end DirectConcatBudgetCore
