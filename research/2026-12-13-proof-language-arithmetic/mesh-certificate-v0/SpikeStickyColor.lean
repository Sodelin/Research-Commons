import SpikeCofinalColor
import SpikeGlobalFloor
set_option autoImplicit false

namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix
open Spike.Stack.Twin.Stair.Binary

def Sticky (s : Nat → Bool) := ∀ i j, i ≤ j → s i = true → s j = true
def StickyColors := ∀ s, Sticky s → CofinalColor s true ∨ CofinalColor s false
def Tail (s : Nat → Bool) (v : Bool) (n : Nat) := ∀ j, n ≤ j → s j = v
def StickyTail := ∀ s, Sticky s → ∃ v n, Tail s v n

theorem sticky_tail (l : DataLPO) : StickyTail := by
  intro s h
  rcases l (fun i => s i = true) (fun i => inferInstanceAs (Decidable (s i = true))) with ⟨i,e⟩ | q
  · exact ⟨true,i,fun j r => h i j r e⟩
  · refine ⟨false,0,?_⟩
    intro j _
    cases e : s j with
    | false => rfl
    | true => exact False.elim (q ⟨j,e⟩)

theorem tail_cofinal {s : Nat → Bool} {v : Bool} {n : Nat} (h : Tail s v n) :
    CofinalColor s v :=
  fun i => ⟨n+i, Nat.le_add_left i n, h _ (Nat.le_add_right n i)⟩

theorem sticky_colors (t : StickyTail) : StickyColors := by
  intro s h
  obtain ⟨v,n,u⟩ := t s h
  cases v with
  | true => exact .inl (tail_cofinal u)
  | false => exact .inr (tail_cofinal u)

theorem sticky_scan {P : Nat → Prop} (d : ∀ n, Decidable (P n)) :
    Sticky (fun j => (scan d (j+1)).isSome) := by
  intro i j g e
  rcases checked d (i+1) with ⟨a,_⟩ | ⟨k,_,r,p,_⟩
  · change (scan d (i+1)).isSome = true at e
    rw [a] at e
    cases e
  · rcases checked d (j+1) with ⟨_,q⟩ | ⟨k,a,_⟩
    · exact False.elim (q k (Nat.lt_of_lt_of_le r (Nat.succ_le_succ g)) p)
    · change (scan d (j+1)).isSome = true
      rw [a]
      rfl

theorem sticky_lpo (h : StickyColors) : DataLPO := by
  intro P d
  rcases h _ (sticky_scan d) with r|c
  · obtain ⟨j,_,u⟩ := r 0
    rcases checked d (j+1) with ⟨e,_⟩ | ⟨i,_,_,p,_⟩
    · change (scan d (j+1)).isSome=true at u
      rw [e] at u
      cases u
    · exact .inl ⟨i,p⟩
  · apply Or.inr
    rintro ⟨i,p⟩
    obtain ⟨j,g,u⟩ := c i
    change (scan d (j+1)).isSome=false at u
    rcases checked d (j+1) with ⟨_,v⟩ | ⟨_,e,_,_⟩
    · exact v i (Nat.lt_succ_of_le g) p
    · rw [e] at u
      cases u

theorem sticky_iff_lpo : StickyColors ↔ DataLPO :=
  ⟨sticky_lpo, fun l => sticky_colors (sticky_tail l)⟩
theorem tail_iff_lpo : StickyTail ↔ DataLPO :=
  ⟨fun t => sticky_lpo (sticky_colors t), sticky_tail⟩
theorem all_to_sticky (q : TwoColors) : StickyTail :=
  sticky_tail (matrix_lpo (matrix_of_colors q))

def dark : Nat → Bool := fun _ => false
def lateLight (n j : Nat) : Bool := if n < j then true else false
theorem late_sticky (n : Nat) : Sticky (lateLight n) := by
  intro i j g e
  unfold lateLight at *
  split at e
  · rename_i a
    exact if_pos (Nat.lt_of_lt_of_le a g)
  · cases e

-- Even a picker correct only for sticky inputs cannot stabilize on any
-- finite prefix of the all-false stream, including the endpoint n.
theorem no_local_picker (pick : (Nat → Bool) → Bool)
    (ok : ∀ s, Sticky s → CofinalColor s (pick s)) (n : Nat) :
    ∃ s, Sticky s ∧ (∀ j, j ≤ n → s j = dark j) ∧ pick s ≠ pick dark := by
  refine ⟨lateLight n, late_sticky n, fun j g => if_neg (Nat.not_lt_of_ge g), ?_⟩
  obtain ⟨j,_,e⟩ := ok dark (fun _ _ _ h => h) 0
  obtain ⟨k,r,f⟩ := ok (lateLight n) (late_sticky n) (n+1)
  have a : lateLight n k = true := if_pos r
  intro u
  have c : true = false := a.symm.trans (f.trans (u.trans e.symm))
  cases c

#print axioms sticky_tail
#print axioms tail_cofinal
#print axioms sticky_colors
#print axioms sticky_scan
#print axioms sticky_lpo
#print axioms sticky_iff_lpo
#print axioms tail_iff_lpo
#print axioms all_to_sticky
#print axioms late_sticky
#print axioms no_local_picker
end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix
