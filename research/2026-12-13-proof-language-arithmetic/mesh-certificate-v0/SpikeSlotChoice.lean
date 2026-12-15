import SpikeMixedSeparator
set_option autoImplicit false
namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix.Mixed
open Spike.Stack.Twin.Stair.Binary

variable (a d : Nat) (g : Nat → Nat)

def slot (j : Nat) := separates (fun i => revised a d g i = j) (blocked a d g j)
def Together := ∃ s : Nat → Bool, ∀ j, slot a d g j (s j)
def Each := ∀ j, ∃ b, slot a d g j b

theorem necessary {s : Nat → Bool} (r : realizes a d g s) : ∀ j, slot a d g j (s j) := by
  obtain ⟨w,h⟩ := r
  let c := cofinal_window w
  intro j
  constructor
  · intro i e
    have u := (greedy_allowed c a g).2.1 i
    rw [h,e] at u
    exact u
  · rintro i ⟨l,b⟩
    cases z : s j with
    | false => rfl
    | true =>
      apply False.elim
      apply Nat.not_le_of_gt b
      rw [←h]
      cases i with
      | zero => exact (nextHit s true a c).property.2.2 j l z
      | succ i =>
        rw [lo, ←h] at l
        exact (nextHit s true _ c).property.2.2 j l z

variable {r : Nat → Bool} (ok : ∀ j, slot a d g j (r j))
include ok in
theorem dark_after (j i : Nat) (b : blocked a d g j i) :
    repair r d j ≠ true := by
  unfold repair
  rcases checked (checkLit r j) (j+d+1) with ⟨e,q⟩|⟨k,e,_⟩
  · exact False.elim (q _ (Nat.lt_succ_of_le
      (Nat.le_trans (below a d g i).2 (Nat.add_le_add_right b.1 _)))
      ⟨Nat.le_of_lt b.2,(ok _).1 i rfl⟩)
  · rw [e]
    change r j ≠ true
    rw [(ok j).2 i b]
    exact Bool.false_ne_true

include ok in
theorem realize_slots : realizes a d g (repair r d) := by
  let w := fixed r d
  refine ⟨w,?_⟩
  have p := greedy_allowed (cofinal_window w) a g
  intro i
  induction i with
  | zero =>
    apply Nat.le_antisymm (revised_bound _ _ _ w _)
    exact Nat.le_of_not_gt (fun b => dark_after a d g ok _ 0 ⟨p.1,b⟩ (p.2.1 0))
  | succ i ih =>
    have u := p.2.2 i
    rw [ih] at u
    apply Nat.le_antisymm (revised_bound _ _ _ w _)
    exact Nat.le_of_not_gt (fun b => dark_after a d g ok _ (i+1) ⟨u,b⟩ (p.2.1 _))


theorem exact_slots : (∃ s, realizes a d g s) ↔ Together a d g :=
  ⟨fun ⟨s,h⟩ => ⟨s,necessary a d g h⟩,
   fun ⟨_,u⟩ => ⟨_,realize_slots a d g u⟩⟩

def Pointwise := ∀ A D G, ∃ s, realizes A D G s
def LLPO := ∀ P Q : Nat → Prop, (∀ i, Decidable (P i)) → (∀ i, Decidable (Q i)) →
  disjoint P Q → ((∀ i, ¬ P i) ∨ (∀ i, ¬ Q i))
def SlotChoice := ∀ A D G, Each A D G → Together A D G

theorem separate_positions (l : LLPO) : Each a d g := by
  intro j
  rcases l (fun i => revised a d g i = j) (blocked a d g j)
    (fun i => inferInstanceAs (Decidable (revised a d g i = j))) (test a d g j)
    (fun i k h => h ▸ clear_end a d g i k) with noEnd | noDark
  · exact ⟨false, fun i h => False.elim (noEnd i h),fun _ _ => rfl⟩
  · exact ⟨true,fun _ _ => rfl,fun i h => False.elim (noDark i h)⟩

theorem pointwise_iff : Pointwise ↔ LLPO ∧ SlotChoice := by
  constructor
  · intro p
    exact ⟨fun _ _ x y h => pointwise_lower x y (p 0 1) h,
      fun x y z _ => (exact_slots x y z).mp (p x y z)⟩
  · rintro ⟨l,k⟩ x y z
    exact (exact_slots x y z).mpr (k x y z (separate_positions x y z l))

def progress (i : Nat) : Bool := if 0 < g i then true else false
variable (c : CofinalColor (progress g) true)

def reach : Nat → Nat
  | 0 => 0
  | j+1 => (nextHit _ true (reach j) c).val + 1

theorem enough (j : Nat) : j ≤ revised a d g (reach g c j) := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    let u := nextHit _ true (reach g c j) c
    have e : 0 < g u.val := by
      have h := u.property.2.1
      unfold progress at h
      split at h
      · assumption
      · cases h
    have l := Nat.le_trans ih (ascending a d g u.property.1)
    change j+1 ≤ revised a d g (u.val + 1)
    rw [revised,if_neg (Nat.ne_of_gt e)]
    exact Nat.le_trans (Nat.lt_of_le_of_lt l (Nat.lt_add_of_pos_right e)) (Nat.le_add_right _ _)

def progressDec (j : Nat) : Decidable (forbidden a d g (fun _ => True) j) :=
  match finiteDec a d g (reach g c (j+1)) j with
  | .isTrue p => .isTrue (by obtain ⟨i,_,h⟩ := p; exact ⟨i,True.intro,h⟩)
  | .isFalse p => .isFalse (by
      rintro ⟨i,_,l,b⟩
      cases Nat.lt_or_ge (reach g c (j+1)) i with
      | inr h => exact p ⟨i,h,l,b⟩
      | inl h =>
        cases i with
        | zero => exact Nat.not_lt_zero _ h
        | succ i =>
          have u := Nat.le_trans (enough a d g c j.succ) (ascending a d g (Nat.le_of_lt_succ h))
          exact Nat.not_le_of_gt (Nat.le_trans u (Nat.le_add_right _ _)) l)

def progressBuild : {s : Nat → Bool // realizes a d g s} :=
  ⟨_,promise a d g _ (progressDec a d g c),fun i =>
    sharp a d g _ (progressDec a d g c) i (fun _ _ => True.intro)⟩

theorem demo_progress : CofinalColor (progress demoGap) true := by
  intro i
  exact ⟨i+3,Nat.le_add_right i 3,rfl⟩

#eval List.map (progressBuild 0 1 demoGap demo_progress).val (List.range 10)
#print axioms demo_progress
#print axioms enough
#print axioms progressDec
#print axioms progressBuild
#print axioms necessary
#print axioms dark_after
#print axioms realize_slots
#print axioms exact_slots
#print axioms separate_positions
#print axioms pointwise_iff
end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix.Mixed
