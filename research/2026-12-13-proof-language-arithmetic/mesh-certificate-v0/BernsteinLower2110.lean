import BernsteinEnvelopeNoChoice2110
set_option autoImplicit false
namespace CoefficientPole.BernsteinLower2110
open BernsteinGeneric2035 (check)
open BernsteinRecursiveGeneric2040 (run)
open BernsteinSplitGeneric2040 (left right)
open BernsteinEnvelope2105 (Bound cap lb rb)

theorem cap_bound (c : Nat → Int) (d : Nat) : Bound d c (cap c d) := by
  have sing (x : Int) : -(max x (-x)) ≤ x ∧ x ≤ max x (-x) := by
    have a := Int.neg_le_neg (Int.le_max_right x (-x))
    rw [Int.neg_neg] at a
    exact ⟨a, Int.le_max_left _ _⟩
  have widen {x m n : Int} (p : -m≤x ∧ x≤m) (q : m≤n) : -n≤x ∧ x≤n :=
    ⟨Int.le_trans (Int.neg_le_neg q) p.1, Int.le_trans p.2 q⟩
  induction d with
  | zero =>
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi,cap]
    exact sing _
  | succ d ih =>
    intro i hi
    rw [cap]
    cases Nat.eq_or_lt_of_le hi with
    | inl h => rw [h]; exact widen (sing _) (Int.le_max_right _ _)
    | inr h => exact widen (ih i (Nat.le_of_lt_succ h)) (Int.le_max_left _ _)

def checkLower (lo : Int) (c : Nat → Int) (d : Nat) : Bool :=
  (List.range (d+1)).all (fun i => decide (lo≤c i))

def runLower (d : Nat) (lo : Int) (c : Nat → Int) : Nat → Bool
  | 0 => checkLower lo c d
  | n+1 => checkLower lo c d ||
      (runLower d ((2:Int)^d*lo) (left d c) n &&
       runLower d ((2:Int)^d*lo) (right d c) n)

theorem check_eq (d : Nat) (lo hi : Int) (c : Nat → Int)
    (h : ∀ i, i≤d → c i≤hi) :
    check lo hi c d = checkLower lo c d := by
  unfold check checkLower
  have lists (l : List Nat) (f g : Nat → Bool) (e : ∀ i, i ∈ l → f i = g i) :
      l.all f = l.all g := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [List.all_cons,List.all_cons,e x List.mem_cons_self,ih]
      exact fun i hi => e i (List.mem_cons_of_mem x hi)
  apply lists
  intro i hi'
  have le := h i (Nat.le_of_lt_succ (List.mem_range.mp hi'))
  by_cases a : lo≤c i
  · simp [a,le]
  · simp [a]

theorem run_eq (d n : Nat) (lo hi : Int) (c : Nat → Int)
    (h : Bound d c hi) :
    run d lo hi c n = runLower d lo c n := by
  induction n generalizing lo hi c with
  | zero =>
    exact check_eq d lo hi c (fun i hi' => (h i hi').2)
  | succ n ih =>
    rw [run,runLower,check_eq d lo hi c (fun i hi' => (h i hi').2)]
    rw [ih _ _ _ (lb h), ih _ _ _ (rb h)]

theorem automatic_equivalence (d n : Nat) (lo : Int) (c : Nat → Int) :
    run d lo (cap c d) c n = runLower d lo c n :=
  run_eq _ _ _ _ _ (cap_bound c d)

#print axioms check_eq
#print axioms automatic_equivalence
end CoefficientPole.BernsteinLower2110
