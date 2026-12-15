import SpikeLadderProbeTrace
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














theorem replay_agreement (flag other : Nat → Bool) (f a d : Nat)
    (h : ∀ j, j∈(logged flag f a d).2 → flag j=other j) :
    logged flag f a d = logged other f a d := by
  induction f generalizing a d with
  | zero => rfl
  | succ f ih =>
    cases d with
    | zero => rfl
    | succ d =>
      let hlf := splitHalf d
      let p := a+hlf.1
      let u := if flag p=true then logged flag f a hlf.1 else logged flag f (p+1) hlf.2
      have e := h p (List.Mem.head u.2)
      have t (j : Nat) (a : j∈u.2) : flag j=other j := h j (List.Mem.tail p a)
      change (u.1,p::u.2) =
        (let v := if other p=true then logged other f a hlf.1 else logged other f (p+1) hlf.2
         ; (v.1,p::v.2))
      by_cases g : flag p = true
      · have v : other p = true := e.symm.trans g
        rw [if_pos v]
        have uu : u = logged flag f a hlf.1 := if_pos g
        have ih' := ih a hlf.1 (fun j m=>t j (uu.symm ▸ m))
        rw [uu,ih']
      have v : ¬other p = true := fun a=>g (e.trans a)
      rw [if_neg v]
      have uu : u = logged flag f (p+1) hlf.2 := if_neg g
      have ih' := ih (p+1) hlf.2 (fun j m=>t j (uu.symm ▸ m))
      rw [uu,ih']

theorem receipt_correct (flag : Nat → Bool) (f a d : Nat) (fuel : d≤f)
    (hi : c.Wins (a+d)) (lo : ∀ j, j<a → ¬c.Wins j)
    (check : ∀ j, j ∈ (logged flag f a d).2 → (flag j=true ↔ c.Wins j)) :
    let k := (logged flag f a d).1
    a≤k ∧ k≤a+d ∧ c.First k := by
  induction f generalizing a d with
  | zero =>
    cases d with
    | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,hi,lo⟩
    | succ d => exact False.elim (Nat.not_succ_le_zero _ fuel)
  | succ f ih =>
    cases d with
    | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,hi,lo⟩
    | succ d =>
      let h := splitHalf d
      let p := a+h.1
      let u := if flag p=true then logged flag f a h.1 else logged flag f (p+1) h.2
      have hp := check p (List.Mem.head u.2)
      have t (j : Nat) (z : j∈u.2) := check j (List.Mem.tail p z)
      have hs : h.1+h.2=d := split_sum d
      have l : h.1≤d := hs ▸ Nat.le_add_right h.1 h.2
      have r : h.2≤d := hs ▸ Nat.le_add_left h.2 h.1
      have m : p≤a+(d+1) := Nat.add_le_add_left (Nat.le_succ_of_le l) a
      have e : p+1+h.2=a+(d+1) := by
        change a+h.1+1+h.2=a+(d+1)
        rw [Nat.add_assoc a h.1 1,Nat.add_assoc a (h.1+1) h.2,
          Nat.add_right_comm h.1 1 h.2,hs]
      have fl := Nat.le_of_succ_le_succ fuel
      change a≤u.1 ∧ u.1≤a+(d+1) ∧ c.First u.1
      by_cases g : flag p=true
      · have uu : u = logged flag f a h.1 := if_pos g
        have v := ih a h.1 (Nat.le_trans l fl) (hp.mp g) lo
          (fun j z=>t j (uu.symm ▸ z))
        rw [uu]
        exact ⟨v.1,Nat.le_trans v.2.1 m,v.2.2⟩
      have uu : u = logged flag f (p+1) h.2 := if_neg g
      have v := ih (p+1) h.2 (Nat.le_trans r fl) (e.symm ▸ hi)
        (fun j l q=>g (hp.mpr (c.strict_persists (Nat.le_of_lt_succ l) q)))
        (fun j z=>t j (uu.symm ▸ z))
      rw [uu]
      exact ⟨Nat.le_trans (Nat.le_add_right a h.1) (Nat.le_trans (Nat.le_succ _) v.1),
        e ▸ v.2.1,v.2.2⟩

def certifyRecorded (flag : Nat → Bool) (f a d : Nat) (fuel : d≤f)
    (hi : c.Wins (a+d)) (lo : ∀ j, j<a → ¬c.Wins j)
    (check : ∀ j, j∈(logged flag f a d).2 → (flag j=true ↔ c.Wins j)) :
    {k : Nat // a≤k ∧ k≤a+d ∧ c.First k} :=
  ⟨(logged flag f a d).1,c.receipt_correct flag f a d fuel hi lo check⟩

#print axioms replay_agreement
#print axioms receipt_correct
#print axioms certifyRecorded
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
