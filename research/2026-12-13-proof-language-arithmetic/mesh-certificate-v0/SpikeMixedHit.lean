import SpikeRepeatedHit
set_option autoImplicit false
namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix.Mixed
open Spike.Stack.Twin.Stair.Binary

variable (a d : Nat) (g : Nat → Nat)
def lo : Nat → Nat
  | 0 => a
  | i+1 => revised a d g i + g i

theorem below (i : Nat) : lo a d g i ≤ revised a d g i ∧ revised a d g i ≤ lo a d g i + d := by
  cases i with
  | zero => exact ⟨Nat.le_add_right _ _,Nat.le_refl _⟩
  | succ i =>
    rw [lo,revised]
    split
    · rename_i e
      rw [e]
      exact ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
    · exact ⟨Nat.le_add_right _ _,Nat.le_refl _⟩

theorem ascending {i j : Nat} (h : i ≤ j) : revised a d g i ≤ revised a d g j := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step j _ ih =>
    exact Nat.le_trans ih (Nat.le_trans (Nat.le_add_right _ _) (below a d g (j+1)).1)

def blocked (j i : Nat) := lo a d g i ≤ j ∧ j < revised a d g i

theorem clear_end (i k : Nat) : ¬blocked a d g (revised a d g i) k := by
  rintro ⟨e,h⟩
  cases Nat.lt_or_ge i k with
  | inr p => exact Nat.not_lt_of_ge (ascending a d g p) h
  | inl p =>
    cases k with
    | zero => exact Nat.not_lt_zero _ p
    | succ k =>
      have b := ascending a d g (Nat.le_of_lt_succ p)
      rw [lo] at e
      rw [revised] at h
      split at h
      · exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right _ _) e) h
      · rename_i nz
        exact Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero nz)) (Nat.le_trans e b)

variable (I : Nat → Prop)
def forbidden (j : Nat) := ∃ i, I i ∧ blocked a d g j i

variable (dec : ∀ j, Decidable (forbidden a d g I j))
def stream (j : Nat) := @ite _ (forbidden a d g I j) (dec j) false true

theorem bright (j : Nat) : stream a d g I dec j = true ↔ ¬forbidden a d g I j := by
  unfold stream
  cases dec j with
  | isTrue p => exact ⟨fun e => (by cases e), fun h => False.elim (h p)⟩
  | isFalse p => exact ⟨fun _ => p,fun _ => rfl⟩

theorem promise : Window (stream a d g I dec) true d := by
  intro j
  cases dec j with
  | isFalse h => exact ⟨j,Nat.le_refl _,Nat.le_add_right _ _,(bright a d g I dec j).mpr h⟩
  | isTrue h =>
    obtain ⟨i,_,l,u⟩ := h
    refine ⟨_,Nat.le_of_lt u,Nat.le_trans (below a d g i).2 (Nat.add_le_add_right l _),?_⟩
    apply (bright a d g I dec _).mpr
    rintro ⟨k,_,p⟩
    exact clear_end a d g i k p

theorem sharp (i : Nat) (h : ∀ k, k ≤ i → I k) :
    greedy _ true (cofinal_window (promise a d g I dec)) a g i = revised a d g i := by
  have p := greedy_allowed (cofinal_window (promise a d g I dec)) a g
  induction i with
  | zero =>
    apply Nat.le_antisymm (revised_bound _ _ _ (promise a d g I dec) _)
    exact Nat.le_of_not_gt (fun b => (bright a d g I dec _).mp (p.2.1 0)
      ⟨0,h _ (Nat.le_refl _),p.1,b⟩)
  | succ i ih =>
    have u := p.2.2 i
    rw [ih (fun k e => h k (Nat.le.step e))] at u
    apply Nat.le_antisymm (revised_bound _ _ _ (promise a d g I dec) _)
    exact Nat.le_of_not_gt (fun b => (bright a d g I dec _).mp (p.2.1 _)
      ⟨i+1,h _ (Nat.le_refl _),u,b⟩)

theorem all_at_once (D : ∀ j, Decidable (forbidden a d g (fun _ => True) j)) :
    ∃ s, ∃ w : Window s true d, ∀ i, greedy s true (cofinal_window w) a g i = revised a d g i :=
  ⟨_,promise a d g _ D, fun i => sharp a d g _ D i (fun _ _ => True.intro)⟩

theorem classical_sharp :
    ∃ s, ∃ w : Window s true d, ∀ i, greedy s true (cofinal_window w) a g i = revised a d g i :=
  all_at_once a d g (fun _ => Classical.propDecidable _)

def test (j : Nat) : ∀ i, Decidable (blocked a d g j i) :=
  fun i => inferInstanceAs (Decidable (lo a d g i ≤ j ∧ j < revised a d g i))

def finiteDec (n j : Nat) : Decidable (forbidden a d g (fun i => i ≤ n) j) :=
  if h : (scan (test a d g j) (n+1)).isSome = true then
    .isTrue (by
      rcases checked (test a d g j) (n+1) with ⟨e,_⟩|⟨i,_,b,p,_⟩
      · rw [e] at h; cases h
      · exact ⟨i,Nat.le_of_lt_succ b,p⟩)
  else .isFalse (by
      rcases checked (test a d g j) (n+1) with ⟨_,q⟩|⟨i,e,_⟩
      · rintro ⟨i,r,p⟩; exact q _ (Nat.lt_succ_of_le r) p
      · rw [e] at h; exact False.elim (h rfl))

theorem finite_sharp (n : Nat) :
    ∃ s, ∃ w : Window s true d, ∀ i, i ≤ n → greedy s true (cofinal_window w) a g i = revised a d g i :=
  ⟨_,promise a d g _ (finiteDec a d g n), fun i b =>
    sharp a d g _ (finiteDec a d g n) i (fun _ e => Nat.le_trans e b)⟩

def lateGap (n k i : Nat) : Nat := if i = n then k else 0

theorem still (n k i : Nat) (h : i ≤ n) : revised 0 1 (lateGap n k) i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have z : lateGap n k i = 0 := if_neg (Nat.ne_of_lt h)
    rw [revised,if_pos z]
    exact ih (Nat.le_of_succ_le h)

theorem no_prefix (pick : (Nat → Nat) → Nat → Bool)
    (w : ∀ gap, Window (pick gap) true 1)
    (ok : ∀ gap i, greedy _ true (cofinal_window (w gap)) 0 gap i = revised 0 1 gap i)
    (n : Nat) :
    ∃ x y, (∀ j, j < n → x j = y j) ∧ pick x 3 ≠ pick y 3 := by
  refine ⟨lateGap n 1,lateGap n 2,fun j h =>
    (if_neg (Nat.ne_of_lt h)).trans (if_neg (Nat.ne_of_lt h)).symm,?_⟩
  have first := (greedy_allowed (cofinal_window (w (lateGap n 1))) 0 (lateGap n 1)).2.1 (n+1)
  have h₁ : lateGap n 1 n = 1 := if_pos rfl
  have h₂ : lateGap n 2 n = 2 := if_pos rfl
  rw [ok, revised, h₁, still n 1 n (Nat.le_refl _)] at first
  change pick (lateGap n 1) 3 = true at first
  intro e
  have hit := e.symm.trans first
  let c := cofinal_window (w (lateGap n 2))
  have past : greedy _ true c 0 (lateGap n 2) n + lateGap n 2 n ≤ 3 := by
    rw [ok,still n 2 n (Nat.le_refl _),h₂]
    exact Nat.le_refl _
  have b : greedy _ true c 0 (lateGap n 2) (n+1) ≤ 3 :=
    (nextHit _ true _ c).property.2.2 _ past hit
  rw [ok,revised,h₂,still n 2 n (Nat.le_refl _)] at b
  exact Nat.lt_irrefl 3 b

#print axioms no_prefix

def demoGap : Nat → Nat
  | 0 => 0
  | 1 => 2
  | 2 => 0
  | _ => 1

#eval List.map (greedy _ true (cofinal_window (promise 0 1 demoGap _ (finiteDec 0 1 demoGap 4))) 0 demoGap) [0,1,2,3,4]

#print axioms below
#print axioms ascending
#print axioms clear_end
#print axioms bright
#print axioms promise
#print axioms sharp
#print axioms all_at_once
#print axioms classical_sharp
#print axioms finiteDec
#print axioms finite_sharp
end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix.Mixed
