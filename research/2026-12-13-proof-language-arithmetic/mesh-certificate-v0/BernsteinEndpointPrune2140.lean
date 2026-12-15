import BernsteinLeafScale2120
set_option autoImplicit false
namespace CoefficientPole.BernsteinEndpointPrune2140
open BernsteinSplitGeneric2040 (left right reverse)
open BernsteinLower2110 (checkLower runLower)

theorem firstChild (d : Nat) (c : Nat → Int) :
    left d c 0=(2:Int)^d*c 0 := by
  unfold left BernsteinGeneric2035.eval
  rw [Nat.sub_zero]

theorem lastChild (d : Nat) (c : Nat → Int) :
    right d c d=(2:Int)^d*c d := by
  unfold right
  change left d (reverse d c) (d-d) = _
  rw [Nat.sub_self,firstChild]
  rfl

theorem required (d n : Nat) (l : Int) (c : Nat → Int) :
    runLower d l c n=true → l≤c 0 ∧ l≤c d := by
  have localBounds {c : Nat → Int} {l : Int} (H : checkLower l c d=true) :
      l≤c 0 ∧ l≤c d := by
    have get (i : Nat) (I : i≤d) := of_decide_eq_true
      (List.all_eq_true.mp H i (List.mem_range.mpr (Nat.lt_succ_of_le I)))
    exact ⟨get 0 (Nat.zero_le _),get d (Nat.le_refl _)⟩
  induction n generalizing l c with
  | zero => exact localBounds
  | succ n ih =>
    intro H
    rw [runLower,Bool.or_eq_true,Bool.and_eq_true] at H
    rcases H with H|⟨A,B⟩
    · exact localBounds H
    · have J := (ih _ _ A).1
      have K := (ih _ _ B).2
      rw [firstChild] at J
      rw [lastChild] at K
      exact ⟨Int.le_of_mul_le_mul_left J (Int.pow_pos (by decide)),
        Int.le_of_mul_le_mul_left K (Int.pow_pos (by decide))⟩

def run (d : Nat) (l : Int) (c : Nat → Int) : Nat → Bool
  | 0 => checkLower l c d
  | n+1 =>
    if l≤c 0 ∧ l≤c d then
      checkLower l c d ||
      (run d (2^d*l) (left d c) n && run d (2^d*l) (right d c) n)
    else false

theorem exact (d n : Nat) (l : Int) (c : Nat → Int) :
    run d l c n=runLower d l c n := by
  induction n generalizing l c with
  | zero => rfl
  | succ n ih =>
    rw [run]
    split
    · rw [runLower,ih,ih]
    · apply Eq.symm
      apply Bool.eq_false_iff.mpr
      intro H
      expose_names
      exact h (required d (n+1) l c H)

#print axioms exact
end CoefficientPole.BernsteinEndpointPrune2140
