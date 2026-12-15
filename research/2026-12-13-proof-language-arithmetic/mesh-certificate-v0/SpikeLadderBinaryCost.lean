import SpikeLadderBinaryBudget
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









def asks (flag : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _+1, _, 0 => 0
  | f+1, a, d+1 =>
    let h := splitHalf d
    let p := a+h.1
    if flag p then asks flag f a h.1+1 else asks flag f (p+1) h.2+1

def capacity : Nat → Nat
  | 0 => 0
  | h+1 => capacity h + capacity h + 1

theorem split_order (n : Nat) :
    (splitHalf n).1≤(splitHalf n).2 ∧ (splitHalf n).2≤(splitHalf n).1+1 := by
  match n with
  | 0 => exact ⟨Nat.le_refl _,Nat.le_succ _⟩
  | 1 => exact ⟨Nat.zero_le _,Nat.le_refl _⟩
  | n+2 => exact ⟨Nat.succ_le_succ (split_order n).1,Nat.succ_le_succ (split_order n).2⟩

theorem child_bound {n t : Nat} (b : n≤t+t) :
    (splitHalf n).1≤t ∧ (splitHalf n).2≤t := by
  let l := (splitHalf n).1
  let r := (splitHalf n).2
  have s : l+r=n := split_sum n
  have a := split_order n
  have e : r≤t := by
    apply Nat.le_of_not_lt
    intro h
    have p : t≤l := Nat.le_of_succ_le_succ (Nat.le_trans h a.2)
    have q : t+t<l+r := Nat.add_lt_add_of_le_of_lt p h
    exact Nat.not_lt_of_ge b (s ▸ q)
  exact ⟨Nat.le_trans a.1 e,e⟩

theorem comparisons (flag : Nat → Bool) (f a n h : Nat) (b : n≤capacity h) :
    asks flag f a n ≤ h := by
  induction h generalizing f a n with
  | zero =>
    cases n with
    | zero =>
      cases f <;> exact Nat.le_refl _
    | succ k => exact False.elim (Nat.not_succ_le_zero _ b)
  | succ h ih =>
    cases n with
    | zero => cases f <;> exact Nat.zero_le _
    | succ k =>
      cases f with
      | zero => exact Nat.zero_le _
      | succ f =>
        have q := child_bound (Nat.le_of_succ_le_succ b)
        by_cases fact : flag (a+(splitHalf k).1) = true
        · change (if flag (a+(splitHalf k).1)=true then asks flag f a (splitHalf k).1+1
              else asks flag f (a+(splitHalf k).1+1) (splitHalf k).2+1) ≤ h+1
          rw [if_pos fact]
          exact Nat.succ_le_succ (ih f a _ q.1)
        change (if flag (a+(splitHalf k).1)=true then asks flag f a (splitHalf k).1+1
            else asks flag f (a+(splitHalf k).1+1) (splitHalf k).2+1) ≤ h+1
        rw [if_neg fact]
        exact Nat.succ_le_succ (ih f _ _ q.2)

theorem award (n : Nat) (t : Fin (n+1) → Bool) (sound : ∀ i, t i=true ↔ c.Wins i.val)
    (win : c.Wins n) :
    let k := (c.findBudget n t sound win).val
    c.Optimal k (c.K k) ∧ cutCount (c.keep k) = k+1 ∧
      less (c.S k) (c.K k) ∧ (∀ j, j<k → ¬less (c.S j) (c.K j)) := by
  let p := c.findBudget n t sound win
  have s := (c.strict_exact p.val).mp p.property.2.1
  exact ⟨(c.keep_optimal p.val).mpr ((c.keep_iff p.val).mp (CutHost.asymm s)),
    c.keep_count p.val,s,fun j q e=>p.property.2.2 j q ((c.strict_exact j).mpr e)⟩

#print axioms split_order
#print axioms child_bound
#print axioms comparisons
#print axioms award
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
