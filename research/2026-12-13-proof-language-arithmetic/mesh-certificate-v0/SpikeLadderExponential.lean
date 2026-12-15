import SpikeLadderBinaryCost
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)



open SignedOrderCore PairArithmetic









open Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix

def Check (c : Segment L) (f : Nat → Bool) :=
  ∀ k, f k = true ↔ c.Wins k

theorem capacity_index (n : Nat) : n≤capacity n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n h => exact Nat.succ_le_succ (Nat.le_trans h (Nat.le_add_right _ _))

theorem sparse_cofinal (f : Nat → Bool) (test : c.Check f) :
    CofinalColor (fun j=>f (capacity j)) true := by
  obtain ⟨N,s⟩ := c.winning_tail
  intro k
  refine ⟨k+N,Nat.le_add_right _ _,(test _).mpr (s _ ?_)⟩
  exact Nat.le_trans (Nat.le_add_left N k) (capacity_index _)

def bracket (f : Nat → Bool) (test : c.Check f) :=
  nextHit (fun j=>f (capacity j)) true 0 (c.sparse_cofinal f test)

theorem bracket_upper (f : Nat → Bool) (test : c.Check f) :
    c.Wins (capacity (c.bracket f test).val) :=
  (test _).mp (c.bracket f test).property.2.1

theorem bracket_before (f : Nat → Bool) (test : c.Check f) {j : Nat}
    (h : j < (c.bracket f test).val) : ¬c.Wins (capacity j) :=
  fun w=>Nat.not_le_of_lt h ((c.bracket f test).property.2.2 j (Nat.zero_le _) ((test _).mpr w))

theorem bracket_zero (f : Nat → Bool) (test : c.Check f) :
    (c.bracket f test).val=0 ↔ c.Wins 0 := by
  constructor
  · intro h
    have g := c.bracket_upper f test
    rw [h] at g
    exact g
  intro h
  exact Nat.eq_zero_of_le_zero ((c.bracket f test).property.2.2 0 (Nat.le_refl _) ((test 0).mpr h))

def finish (f : Nat → Bool) (test : c.Check f) (a d : Nat)
    (hi : c.Wins (a+d)) (lo : ∀ k, k<a → ¬c.Wins k) :
    {k : Nat // a≤k ∧ k≤a+d ∧ c.First k} := by
  have mon (p q : Nat) (h : p≤q) (_ : q≤a+d) (w : f p=true) : f q=true :=
    (test q).mpr (c.strict_persists h ((test p).mp w))
  have z := binary_correct f (a+d) mon d a d (Nat.le_refl _) (Nat.le_refl _)
    ((test _).mpr hi) (fun j h t=>lo j h ((test _).mp t))
  exact ⟨_,z.1,z.2.1,(test _).mp z.2.2.1,fun j h w=>z.2.2.2 j h ((test _).mpr w)⟩

def exponentialBudget (f : Nat → Bool) (test : c.Check f) :
    {k : Nat // k≤capacity (c.bracket f test).val ∧ c.First k} := by
  have go (j : Nat) (eq : (c.bracket f test).val = j) :
      {k : Nat // k≤capacity j ∧ c.First k} := by
    cases j with
    | zero =>
      have h := (c.bracket_zero f test).mp eq
      exact ⟨0,Nat.le_refl _,c.first_zero.mpr h⟩
    | succ j =>
      let p := capacity j
      have r : (p+1)+p = capacity (j+1) := Nat.add_right_comm _ _ _
      have hi := c.bracket_upper f test
      have lo : ¬c.Wins p :=
        c.bracket_before f test (eq.symm ▸ Nat.lt_succ_self j)
      have w := c.finish f test (p+1) p (r.symm ▸ (eq ▸ hi))
        (fun k h q=>lo (c.strict_persists (Nat.le_of_lt_succ h) q))
      exact ⟨w.val,r ▸ w.property.2.1,w.property.2.2⟩
  exact go _ rfl

theorem exponential_zero (f : Nat → Bool) (test : c.Check f) :
    (c.exponentialBudget f test).val=0 ↔ c.Wins 0 := by
  constructor
  · intro h
    have e := (c.exponentialBudget f test).property.2.1
    rw [h] at e
    exact e
  intro w
  have b := (c.bracket_zero f test).mpr w
  have h := (c.exponentialBudget f test).property.1
  have d : capacity (c.bracket f test).val=0 := congrArg capacity b
  exact Nat.eq_zero_of_le_zero (Nat.le_trans h (Nat.le_of_eq d))

#print axioms sparse_cofinal
#print axioms bracket
#print axioms finish
#print axioms exponentialBudget
#print axioms exponential_zero
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
