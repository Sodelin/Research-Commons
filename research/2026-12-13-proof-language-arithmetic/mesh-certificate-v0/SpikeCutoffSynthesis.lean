import SpikeCutoffQueryLower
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

























namespace CutoffInformation












namespace QueryLower

def synth : (H : Nat) → Nat → Nat → Tree H
  | 0, a, _ => .halt a
  | _+1, a, 0 => .halt a
  | H+1, a, d+1 =>
    let h := splitHalf d
    let p := a+h.1
    .ask p (synth H a h.1) (synth H (p+1) h.2)

theorem synth_correct (H a d : Nat) (h : d≤capacity H) : Correct (synth H a d) a d := by
  induction H generalizing a d with
  | zero =>
    have z := Nat.eq_zero_of_le_zero h
    intro k l r
    change a=k
    have t : a+d=a := congrArg (fun n=>a+n) z
    exact Nat.le_antisymm l (Nat.le_trans r (Nat.le_of_eq t))
  | succ H ih =>
    cases d with
    | zero =>
      intro k l r
      change a=k
      exact Nat.le_antisymm l r
    | succ d =>
      let q := splitHalf d
      let p := a+q.1
      have c := child_bound (Nat.le_of_succ_le_succ h)
      have s : q.1+q.2=d := split_sum d
      have j : p+1+q.2=a+d+1 := by
        change a+q.1+1+q.2=a+d+1
        rw [Nat.add_assoc a q.1 1,Nat.add_assoc a (q.1+1) q.2,
          Nat.add_right_comm q.1 1 q.2,s]
        rfl
      intro k a₀ b₀
      change (if k≤p then (synth H a q.1).out k else (synth H (p+1) q.2).out k)=k
      by_cases b : k≤p
      · rw [if_pos b]
        exact ih a q.1 c.1 k a₀ b
      rw [if_neg b]
      exact ih (p+1) q.2 c.2 k (Nat.lt_of_not_ge b)
        (Nat.le_trans b₀ (Nat.le_of_eq j.symm))

private theorem width_exact {a b : Nat} (h : a≤b) : a+(b-a)=b := by
  induction a generalizing b with
  | zero => exact Nat.zero_add _
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ b => rw [Nat.succ_sub_succ_eq_sub,Nat.succ_add,ih (Nat.le_of_succ_le_succ h)]

def fromReceipts (H : Nat) (xs : List Entry) (hi : Nat) : Tree H :=
  synth H (Lower xs) (hi-Lower xs)

theorem reconstruct (H : Nat) (xs : List Entry) (hi : Nat) (u : Upper xs=some hi)
    (a : Lower xs≤hi) (b : hi-Lower xs≤capacity H) (k : Nat) (fit : Fits k xs) :
    (fromReceipts H xs hi).out k=k := by
  have r := (interval_exact k xs).mp fit
  exact synth_correct H _ _ b k r.1
    (Nat.le_trans (Eq.mp (congrArg (BoundAbove k) u) r.2) (Nat.le_of_eq (width_exact a).symm))

theorem optimal_complete (H : Nat) (xs : List Entry) (hi : Nat)
    (u : Upper xs=some hi) (a : Lower xs≤hi) :
    (∃ t : Tree H, ∀ k,Fits k xs → t.out k=k) ↔ hi-Lower xs≤capacity H :=
  ⟨fun ⟨t,h⟩=>receipt_lower t xs hi u a h,
   fun b=>⟨fromReceipts H xs hi,reconstruct H xs hi u a b⟩⟩

#print axioms synth_correct
#print axioms reconstruct
#print axioms optimal_complete
end QueryLower
end CutoffInformation
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
