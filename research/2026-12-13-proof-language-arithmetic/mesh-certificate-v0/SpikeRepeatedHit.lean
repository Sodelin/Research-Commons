import SpikeWindowHit
set_option autoImplicit false
namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix
open Spike.Stack.Twin.Stair.Binary

variable (start d : Nat) (gap : Nat → Nat)
def threshold : Nat → Nat
  | 0 => start
  | i+1 => cutoffSchedule start d gap i + gap i

theorem at_end (i : Nat) : cutoffSchedule start d gap i = threshold start d gap i + d := by
  cases i <;> rfl

variable (pos : ∀ i, 0 < gap i)
include pos in
theorem later {i j : Nat} (h : i < j) :
    cutoffSchedule start d gap i < threshold start d gap j := by
  induction h with
  | refl => exact Nat.lt_add_of_pos_right (pos _)
  | @step j _ ih =>
    exact Nat.lt_trans (Nat.lt_of_lt_of_le ih
      (show threshold start d gap j ≤ cutoffSchedule start d gap j from by
        rw [at_end]; exact Nat.le_add_right _ _)) (Nat.lt_add_of_pos_right (pos _))

include pos in
theorem indexBound (i : Nat) : i ≤ threshold start d gap i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    have h := later start d gap pos (Nat.lt_succ_self i)
    rw [at_end] at h
    exact Nat.lt_of_le_of_lt (Nat.le_trans ih (Nat.le_add_right _ d)) h

def Blackout (j i : Nat) := threshold start d gap i ≤ j ∧ j < cutoffSchedule start d gap i

def holeTest (j : Nat) : ∀ i, Decidable (Blackout start d gap j i) :=
  fun i => inferInstanceAs (Decidable (threshold start d gap i ≤ j ∧ j < cutoffSchedule start d gap i))

def worst (j : Nat) : Bool := !(scan (holeTest start d gap j) (j+1)).isSome

include pos in
theorem lit_iff (j : Nat) :
    worst start d gap j = true ↔ ∀ i, ¬Blackout start d gap j i := by
  unfold worst
  rcases checked (holeTest start d gap j) (j+1) with ⟨e,q⟩|⟨i,e,_,p,_⟩
  · rw [e]
    exact ⟨fun _ i h => q i (Nat.lt_succ_of_le (Nat.le_trans (indexBound start d gap pos i) h.1)) h,
      fun _ => rfl⟩
  · rw [e]
    exact ⟨fun h => (by cases h), fun h => False.elim (h i p)⟩

include pos in
theorem end_lit (i : Nat) :
    worst start d gap (cutoffSchedule start d gap i) = true := by
  apply (lit_iff start d gap pos _).mpr
  rintro j ⟨a,b⟩
  cases Nat.lt_or_ge i j with
  | inl h => exact Nat.not_le_of_gt (later start d gap pos h) a
  | inr h =>
    cases Nat.eq_or_lt_of_le h with
    | inl h => subst j; exact Nat.lt_irrefl _ b
    | inr h =>
      have g := later start d gap pos h
      rw [at_end start d gap i] at b
      exact Nat.not_le_of_gt (Nat.lt_trans b g) (Nat.le_add_right _ _)

include pos in
theorem worst_window : Window (worst start d gap) true d := by
  intro j
  rcases checked (holeTest start d gap j) (j+1) with ⟨e,_⟩|⟨i,_,_,p,_⟩
  · refine ⟨j,Nat.le_refl _,Nat.le_add_right _ _,?_⟩
    unfold worst
    rw [e]
    rfl
  · refine ⟨_,Nat.le_of_lt p.2,?_,end_lit start d gap pos i⟩
    rw [at_end]
    exact Nat.add_le_add_right p.1 d

include pos in
theorem simultaneous (i : Nat) :
    greedy _ true (cofinal_window (worst_window start d gap pos)) start gap i =
      cutoffSchedule start d gap i := by
  have h := greedy_allowed (cofinal_window (worst_window start d gap pos)) start gap
  induction i with
  | zero =>
    apply Nat.le_antisymm (scheduler_bound (worst_window start d gap pos) start gap 0)
    exact Nat.le_of_not_gt (fun b => (lit_iff start d gap pos _).mp (h.2.1 0) 0 ⟨h.1,b⟩)
  | succ i ih =>
    apply Nat.le_antisymm (scheduler_bound (worst_window start d gap pos) start gap (i+1))
    have g := h.2.2 i
    rw [ih] at g
    exact Nat.le_of_not_gt (fun b => (lit_iff start d gap pos _).mp (h.2.1 (i+1)) (i+1) ⟨g,b⟩)

theorem reused {s : Nat → Bool} {v : Bool} (c : CofinalColor s v)
    (i : Nat) (z : gap i = 0) :
    greedy s v c start gap (i+1) = greedy s v c start gap i := by
  have h := greedy_allowed c start gap
  apply Nat.le_antisymm
  · exact (nextHit s v (greedy s v c start gap i + gap i) c).property.2.2 _
      (by rw [z]; exact Nat.le_refl _) (h.2.1 i)
  · have g := h.2.2 i
    rw [z] at g
    exact g

theorem sharp_iff (hd : 0 < d) :
    (∃ s, ∃ w : Window s true d, ∀ i, greedy s true (cofinal_window w) start gap i =
      cutoffSchedule start d gap i) ↔ ∀ i, 0 < gap i := by
  constructor
  · rintro ⟨s,w,h⟩ i
    apply Nat.pos_of_ne_zero
    intro z
    have a := reused start gap (cofinal_window w) i z
    rw [h (i+1), h i, cutoffSchedule, z] at a
    exact Nat.ne_of_gt (Nat.lt_add_of_pos_right hd) a
  · exact fun p => ⟨_,worst_window start d gap p,simultaneous start d gap p⟩

theorem zero_sharp {s : Nat → Bool} (w : Window s true 0) (i : Nat) :
    greedy s true (cofinal_window w) start gap i = cutoffSchedule start 0 gap i := by
  have h := greedy_allowed (cofinal_window w) start gap
  induction i with
  | zero => exact Nat.le_antisymm (scheduler_bound w start gap 0) h.1
  | succ i ih =>
    have g := h.2.2 i
    rw [ih] at g
    exact Nat.le_antisymm (scheduler_bound w start gap (i+1)) g

def revised : Nat → Nat
  | 0 => start+d
  | i+1 => if gap i = 0 then revised i else revised i + gap i + d

theorem revised_bound {s : Nat → Bool} (w : Window s true d) (i : Nat) :
    greedy s true (cofinal_window w) start gap i ≤ revised start d gap i := by
  induction i with
  | zero => exact scheduler_bound w start gap 0
  | succ i ih =>
    rw [revised]
    split
    · rename_i z
      rw [reused start gap _ i z]
      exact ih
    · exact Nat.le_trans ((window_latency (cofinal_window w)).mp w
        (greedy s true (cofinal_window w) start gap i + gap i))
        (Nat.add_le_add_right (Nat.add_le_add_right ih _) _)

#print axioms zero_sharp
#print axioms revised_bound
#print axioms reused
#print axioms sharp_iff
#print axioms later
#print axioms indexBound
#print axioms lit_iff
#print axioms end_lit
#print axioms worst_window
#print axioms simultaneous
#eval greedy _ true (cofinal_window (worst_window 2 3 (fun i => i+1) (fun i => Nat.succ_pos i))) 2 (fun i => i+1) 4
end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix
