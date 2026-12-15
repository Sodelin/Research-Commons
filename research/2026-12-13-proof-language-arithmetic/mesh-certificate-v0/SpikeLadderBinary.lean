import SpikeLadderReceipts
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








def splitHalf : Nat → Nat × Nat
  | 0 => (0,0)
  | 1 => (0,1)
  | n+2 => ((splitHalf n).1+1,(splitHalf n).2+1)

theorem split_sum (n : Nat) : (splitHalf n).1+(splitHalf n).2=n := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n+2 =>
    change ((splitHalf n).1+1)+((splitHalf n).2+1)=n+2
    rw [Nat.add_succ,Nat.add_right_comm _ 1 (splitHalf n).2,split_sum n]

def binary (flag : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, a, d => a+d
  | _+1, a, 0 => a
  | f+1, a, d+1 =>
    let h := splitHalf d
    let p := a+h.1
    if flag p then binary flag f a h.1 else binary flag f (p+1) h.2

theorem binary_correct (flag : Nat → Bool) (n : Nat)
    (mono : ∀ a b, a≤b → b≤n → flag a = true → flag b = true)
    (f a d : Nat) (bound : a+d≤n) (fuel : d≤f)
    (endHit : flag (a+d) = true) (startQuiet : ∀ j, j<a → flag j ≠ true) :
    let k := binary flag f a d
    a≤k ∧ k≤a+d ∧ flag k = true ∧ ∀ j, j<k → flag j ≠ true := by
  induction f generalizing a d with
  | zero =>
    cases d with
    | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,endHit,startQuiet⟩
    | succ d => exact False.elim (Nat.not_succ_le_zero _ fuel)
  | succ f ih =>
    cases d with
    | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,endHit,startQuiet⟩
    | succ d =>
      let h := splitHalf d
      let p := a+h.1
      have hsum : h.1+h.2=d := split_sum d
      have hl : h.1≤d := hsum ▸ Nat.le_add_right h.1 h.2
      have hr : h.2≤d := hsum ▸ Nat.le_add_left h.2 h.1
      have fp := Nat.le_of_succ_le_succ fuel
      have ptop : p≤a+(d+1) := Nat.add_le_add_left (Nat.le_succ_of_le hl) a
      have rend : p+1+h.2=a+(d+1) := by
        change a+h.1+1+h.2 = a+(d+1)
        rw [Nat.add_assoc a h.1 1,Nat.add_assoc a (h.1+1) h.2,
          Nat.add_right_comm h.1 1 h.2,hsum]
      by_cases hit : flag p = true
      · change (let k := if flag p = true then binary flag f a h.1 else binary flag f (p+1) h.2
          ; a≤k ∧ k≤a+(d+1) ∧ flag k=true ∧ ∀ j, j<k → flag j≠true)
        rw [if_pos hit]
        have z := ih a h.1 (Nat.le_trans ptop bound) (Nat.le_trans hl fp) hit startQuiet
        exact ⟨z.1,Nat.le_trans z.2.1 ptop,z.2.2⟩
      · change (let k := if flag p = true then binary flag f a h.1 else binary flag f (p+1) h.2
          ; a≤k ∧ k≤a+(d+1) ∧ flag k=true ∧ ∀ j, j<k → flag j≠true)
        rw [if_neg hit]
        have z := ih (p+1) h.2 (rend.symm ▸ bound) (Nat.le_trans hr fp) (rend.symm ▸ endHit)
          (fun j l w=>hit (mono j p (Nat.le_of_lt_succ l) (Nat.le_trans ptop bound) w))
        exact ⟨Nat.le_trans (Nat.le_add_right a _) (Nat.le_trans (Nat.le_succ _) z.1),
          rend ▸ z.2.1,z.2.2⟩

#print axioms split_sum
#print axioms binary_correct
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
