import SpikeGreedyHit
set_option autoImplicit false
namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix
open Spike.Stack.Twin.Stair.Binary

variable {s : Nat → Bool} {v : Bool} {d : Nat}
def Window (s : Nat → Bool) (v : Bool) (d : Nat) :=
  ∀ n, ∃ j, n ≤ j ∧ j ≤ n+d ∧ s j = v

theorem cofinal_window (w : Window s v d) : CofinalColor s v := by
  intro n
  obtain ⟨j,g,_,p⟩ := w n
  exact ⟨j,g,p⟩

def testOffset (s : Nat → Bool) (v : Bool) (n : Nat) :
    ∀ i, Decidable (s (n+i) = v) := fun _ => inferInstance

-- The finite scan has no cofinality argument, and reads offsets 0 through d.
def probeWindow (s : Nat → Bool) (v : Bool) (n d : Nat) : Option Nat :=
  (scan (testOffset s v n) (d+1)).map (fun i => n+i)

private theorem off {n j : Nat} (h : n ≤ j) : ∃ k, n+k = j := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | step _ ih =>
    obtain ⟨k,rfl⟩ := ih
    exact ⟨k+1,rfl⟩

private theorem cancelLeft {n i j : Nat} (h : n+i ≤ n+j) : i ≤ j := by
  induction n with
  | zero =>
    rw [Nat.zero_add,Nat.zero_add] at h
    exact h
  | succ n ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem probe_exact (c : CofinalColor s v) (n d : Nat) :
    probeWindow s v n d =
      if (nextHit s v n c).val ≤ n+d then some (nextHit s v n c).val else none := by
  let m := nextHit s v n c
  have t : Earliest s v n m.val := m.property
  unfold probeWindow
  rcases checked (testOffset s v n) (d+1) with ⟨e,q⟩|⟨k,e,b,p,r⟩
  · rw [e, if_neg]
    · rfl
    intro h
    have g : m.val ≤ n+d := h
    obtain ⟨u₀,z⟩ := off t.1
    have u := cancelLeft (Nat.le_trans (Nat.le_of_eq z) g)
    exact q _ (Nat.lt_succ_of_le u) ((congrArg s z).trans t.2.1)
  · have g := t.2.2 (n+k) (Nat.le_add_right n k) p
    obtain ⟨u₀,z⟩ := off t.1
    have u : k ≤ u₀ := Nat.le_of_not_gt (fun f => r _ f ((congrArg s z).trans t.2.1))
    have a := Nat.le_trans (Nat.add_le_add_left u n) (Nat.le_of_eq z)
    have p' := Nat.le_trans g (Nat.add_le_add_left (Nat.le_of_lt_succ b) n)
    rw [e, if_pos p']
    exact congrArg some (Nat.le_antisymm a g)

theorem window_latency (c : CofinalColor s v) :
    Window s v d ↔ ∀ n, (nextHit s v n c).val ≤ n+d := by
  constructor
  · intro w n
    obtain ⟨j,g,b,p⟩ := w n
    exact Nat.le_trans ((nextHit s v n c).property.2.2 j g p) b
  · intro h n
    let m := nextHit s v n c
    exact ⟨m.val,m.property.1,h n,m.property.2.1⟩

def cutoffSchedule (start d : Nat) (gap : Nat → Nat) : Nat → Nat
  | 0 => start+d
  | i+1 => cutoffSchedule start d gap i + gap i + d

theorem scheduler_bound (w : Window s v d) (start : Nat) (gap : Nat → Nat) (i : Nat) :
    greedy s v (cofinal_window w) start gap i ≤ cutoffSchedule start d gap i := by
  have a := (window_latency (cofinal_window w)).mp w
  induction i with
  | zero => exact a start
  | succ i ih =>
    exact Nat.le_trans (a (greedy s v (cofinal_window w) start gap i + gap i))
      (Nat.add_le_add_right (Nat.add_le_add_right ih _) _)

def hole (n d j : Nat) : Bool := if j < n then true else if n+d ≤ j then true else false
theorem hole_window (n d : Nat) : Window (hole n d) true d := by
  intro j
  cases Nat.lt_or_ge j n with
  | inl h => exact ⟨j,Nat.le_refl _,Nat.le_add_right j d, if_pos h⟩
  | inr h =>
    have a := Nat.add_le_add_right h d
    exact ⟨j+d,Nat.le_add_right j d,Nat.le_refl _,
      (if_neg (Nat.not_lt_of_ge (Nat.le_trans h (Nat.le_add_right j d)))).trans (if_pos a)⟩

theorem hole_exact (n d : Nat) :
    (nextHit (hole n d) true n (cofinal_window (hole_window n d))).val = n+d := by
  let m := nextHit (hole n d) true n (cofinal_window (hole_window n d))
  have e := m.property.2.1
  unfold hole at e
  rw [if_neg (Nat.not_lt_of_ge m.property.1)] at e
  apply Nat.le_antisymm ((window_latency _).mp (hole_window n d) n)
  exact Nat.le_of_not_gt (fun g => by rw [if_neg (Nat.not_le_of_gt g)] at e; cases e)

#print axioms cofinal_window
#print axioms probe_exact
#print axioms window_latency
#print axioms scheduler_bound
#print axioms hole_window
#print axioms hole_exact
#eval probeWindow (hole 7 12) true 7 11
#eval probeWindow (hole 7 12) true 7 12
end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix
