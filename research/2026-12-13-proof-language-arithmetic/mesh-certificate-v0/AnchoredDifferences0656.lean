namespace AnchoredDifferences0656

abbrev Trace := Nat → Int
def EndsAtZero (x : Trace) : Prop := ∃ N, ∀ n, N ≤ n → x n = 0
def delta (x : Trace) (i : Nat) := x i - x (i+1)
def sumPrefix (d : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumPrefix d n + d n

theorem telescope (x : Trace) (n : Nat) : sumPrefix (delta x) n = x 0 - x n := by
  induction n with
  | zero =>
    change 0 = x 0 - x 0
    rw [Int.sub_self]
  | succ n h =>
    change sumPrefix (delta x) n + (x n - x (n+1)) = x 0 - x (n+1)
    rw [h]
    omega

theorem readoutAtKnownAnchor (x : Trace) (N : Nat) (H : x N = 0) :
    sumPrefix (delta x) N = x 0 := by
  rw [telescope, H, Int.sub_zero]

theorem wholeTraceIdentified {x y : Trace} (X : EndsAtZero x) (Y : EndsAtZero y)
    (D : ∀ n, delta x n = delta y n) : ∀ n, x n = y n := by
  obtain ⟨a,A⟩ := X
  obtain ⟨b,B⟩ := Y
  have const (n : Nat) : x n - y n = x 0 - y 0 := by
    induction n with
    | zero => rfl
    | succ n h =>
      have e := D n
      unfold delta at e
      omega
  have endX := A (max a b) (Nat.le_max_left _ _)
  have endY := B (max a b) (Nat.le_max_right _ _)
  have atEnd := const (max a b)
  rw [endX,endY,Int.sub_self] at atEnd
  intro n
  have e := const n
  omega

private def upper : List Nat → Nat
  | [] => 0
  | i :: is => max i (upper is)

private theorem leUpper {i : Nat} {is : List Nat} (h : i ∈ is) : i ≤ upper is := by
  induction is with
  | nil => cases h
  | cons a as ih =>
    cases List.mem_cons.mp h with
    | inl e => exact e ▸ Nat.le_max_left a (upper as)
    | inr w => exact Nat.le_trans (ih w) (Nat.le_max_right a (upper as))

/-- Even among eventually-zero integer traces, every finite difference
menu permits any prescribed initial offset, while all differences fix it. -/
theorem anyFiniteMenuAllowsOffset (x : Trace) (X : EndsAtZero x) (is : List Nat) (c : Int) :
    ∃ y : Trace, EndsAtZero y ∧ y 0 = x 0 + c ∧
      ∀ i, i ∈ is → delta y i = delta x i := by
  let k := upper is + 1
  let y : Trace := fun n => if n ≤ k then x n + c else x n
  obtain ⟨a,A⟩ := X
  refine ⟨y, ⟨max a (k+1),?_⟩, ?_, ?_⟩
  · intro n H
    have m := Nat.le_trans (Nat.le_max_left a (k+1)) H
    have l := Nat.le_trans (Nat.le_max_right a (k+1)) H
    have e : ¬ n ≤ k := by omega
    simp only [y,if_neg e,A n m]
  · simp only [y,if_pos (Nat.zero_le k)]
  · intro i E
    have e := leUpper E
    have a : i ≤ k := Nat.le_trans e (Nat.le_succ _)
    have b : i+1 ≤ k := Nat.succ_le_succ e
    simp only [delta,y,if_pos a,if_pos b]
    omega

#print axioms readoutAtKnownAnchor
#print axioms wholeTraceIdentified
#print axioms anyFiniteMenuAllowsOffset
end AnchoredDifferences0656
