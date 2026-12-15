import SpikeCofinalColor
set_option autoImplicit false
namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix

variable {s : Nat → Bool} {v : Bool}

def Wait (s : Nat → Bool) (v : Bool) (j n : Nat) := s n ≠ v ∧ j = n+1

theorem accessible_hit {n j : Nat} (e : s j = v) (h : n ≤ j) : Acc (Wait s v) n := by
  have delta : ∃ k, j = n+k := by
    clear e
    induction h with
    | refl => exact ⟨0,rfl⟩
    | step _ ih =>
      obtain ⟨k,rfl⟩ := ih
      exact ⟨k+1,rfl⟩
  obtain ⟨k,rfl⟩ := delta
  clear h
  induction k generalizing n with
  | zero => exact .intro _ (fun _ a => False.elim (a.1 e))
  | succ k ih =>
    apply Acc.intro
    rintro _ ⟨_,rfl⟩
    apply ih
    rw [Nat.succ_add, ← Nat.add_succ]
    exact e

def Earliest (s : Nat → Bool) (v : Bool) (n j : Nat) :=
  n ≤ j ∧ s j = v ∧ ∀ k, n ≤ k → s k = v → j ≤ k

structure Position (s : Nat → Bool) (v : Bool) (_c : CofinalColor s v) where
  index : Nat

theorem accPos {c : CofinalColor s v} (n : Nat) (a : Acc (Wait s v) n) :
    Acc (fun x y : Position s v c => Wait s v x.index y.index) ⟨n⟩ := by
  induction a with
  | intro n _ ih =>
    apply Acc.intro
    rintro ⟨k⟩ g
    exact ih k g

local instance posOrder (s : Nat → Bool) (v : Bool) (c : CofinalColor s v) :
    WellFoundedRelation (Position s v c) where
  rel x y := Wait s v x.index y.index
  wf := ⟨fun ⟨n⟩ => by obtain ⟨j,h,e⟩ := c n; exact accPos n (accessible_hit e h)⟩

def nextHit (s : Nat → Bool) (v : Bool) (n : Nat) (c : CofinalColor s v) :
    {j : Nat // Earliest s v n j} :=
  if h : s n = v then ⟨n, Nat.le_refl _,h,fun _ g _ => g⟩ else
      let t := nextHit s v (n+1) c
      ⟨t.val, Nat.le_of_succ_le t.property.1,t.property.2.1,fun k g p =>
        t.property.2.2 k (Nat.lt_of_le_of_ne g (fun q => h (q.symm ▸ p))) p⟩
termination_by (⟨n⟩ : Position s v c)
decreasing_by exact ⟨h,rfl⟩

def greedy (s : Nat → Bool) (v : Bool) (c : CofinalColor s v) (start : Nat)
    (gap : Nat → Nat) : Nat → Nat
  | 0 => (nextHit s v start c).val
  | i+1 => (nextHit s v (greedy s v c start gap i + gap i) c).val

def Allowed (s : Nat → Bool) (v : Bool) (start : Nat) (gap a : Nat → Nat) :=
  start ≤ a 0 ∧ (∀ i, s (a i) = v) ∧ ∀ i, a i + gap i ≤ a (i+1)

variable (c : CofinalColor s v) (start : Nat) (gap : Nat → Nat)

theorem greedy_allowed : Allowed s v start gap (greedy s v c start gap) := by
  constructor
  · exact (nextHit s v start c).property.1
  constructor
  · intro i
    cases i with
    | zero => exact (nextHit s v start c).property.2.1
    | succ i => exact (nextHit s v (greedy s v c start gap i + gap i) c).property.2.1
  · intro i
    exact (nextHit s v (greedy s v c start gap i + gap i) c).property.1

theorem optimal {a : Nat → Nat} (h : Allowed s v start gap a) (i : Nat) :
    greedy s v c start gap i ≤ a i := by
  induction i with
  | zero => exact (nextHit s v start c).property.2.2 _ h.1 (h.2.1 0)
  | succ i ih =>
    exact (nextHit s v (greedy s v c start gap i + gap i) c).property.2.2 _
      (Nat.le_trans (Nat.add_le_add_right ih _) (h.2.2 i)) (h.2.1 (i+1))

theorem exact_deadlines (deadline : Nat → Nat) :
    (∃ a, Allowed s v start gap a ∧ ∀ i, a i ≤ deadline i) ↔
    ∀ i, greedy s v c start gap i ≤ deadline i := by
  constructor
  · rintro ⟨a,h,r⟩ i
    exact Nat.le_trans (optimal c start gap h i) (r i)
  · exact fun h => ⟨_,greedy_allowed c start gap,h⟩

def afterFour (i : Nat) := if 4 ≤ i then true else false
theorem afterFourTrue : CofinalColor afterFour true :=
  fun n => ⟨4+n,Nat.le_add_left n 4,if_pos (Nat.le_add_right 4 n)⟩

#print axioms accessible_hit
#print axioms accPos
#print axioms nextHit
#print axioms greedy
#print axioms greedy_allowed
#print axioms optimal
#print axioms exact_deadlines
#print axioms afterFourTrue
#eval greedy afterFour true afterFourTrue 0 (fun i => i+1) 5
end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix
