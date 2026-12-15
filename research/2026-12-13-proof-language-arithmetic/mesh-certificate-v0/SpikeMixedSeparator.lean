import SpikeMixedHit
set_option autoImplicit false
namespace Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix.Mixed
open Spike.Stack.Twin.Stair.Binary

def disjoint (P Q : Nat → Prop) := ∀ i k, P i → Q k → False
def separates (P Q : Nat → Prop) (b : Bool) :=
  (∀ i, P i → b = true) ∧ (∀ i, Q i → b = false)

def Separator := ∀ P Q : Nat → Prop, (∀ i, Decidable (P i)) → (∀ i, Decidable (Q i)) →
  disjoint P Q → {b : Bool // separates P Q b}

def realizes (a d : Nat) (g : Nat → Nat) (s : Nat → Bool) :=
  ∃ w : Window s true d, ∀ i, greedy s true (cofinal_window w) a g i = revised a d g i

def Builder := ∀ a d : Nat, ∀ g : Nat → Nat, {s : Nat → Bool // realizes a d g s}

def checkLit (s : Nat → Bool) (j : Nat) : ∀ i, Decidable (j ≤ i ∧ s i = true) :=
  fun i => inferInstanceAs (Decidable (j ≤ i ∧ s i = true))

def repair (s : Nat → Bool) (d j : Nat) : Bool :=
  match scan (checkLit s j) (j+d+1) with
  | none => true
  | some _ => s j

theorem keeps (s : Nat → Bool) (d j : Nat) (h : s j = true) : repair s d j = true := by
  unfold repair
  split
  · rfl
  · exact h

theorem fixed (s : Nat → Bool) (d : Nat) : Window (repair s d) true d := by
  intro j
  rcases checked (checkLit s j) (j+d+1) with ⟨e,_⟩|⟨k,_,b,⟨l,p⟩,_⟩
  · refine ⟨j,Nat.le_refl _,Nat.le_add_right _ _,?_⟩
    unfold repair
    rw [e]
  · exact ⟨k,l,Nat.le_of_lt_succ b,keeps _ _ _ p⟩

variable (a d : Nat) (g : Nat → Nat)
def raw (pick : Separator) (j : Nat) : Bool :=
  (pick (fun i => revised a d g i = j) (blocked a d g j)
    (fun i => inferInstanceAs (Decidable (revised a d g i = j))) (test a d g j)
    (fun i k h => h ▸ clear_end a d g i k)).val

theorem raw_ok (pick : Separator) (j : Nat) :
    separates (fun i => revised a d g i = j) (blocked a d g j) (raw a d g pick j) :=
  (pick (fun i => revised a d g i = j) (blocked a d g j)
    (fun i => inferInstanceAs (Decidable (revised a d g i = j))) (test a d g j)
    (fun i k h => h ▸ clear_end a d g i k)).property

theorem dark_stays (pick : Separator) (j i : Nat) (b : blocked a d g j i) :
    repair (raw a d g pick) d j ≠ true := by
  unfold repair
  rcases checked (checkLit (raw a d g pick) j) (j+d+1) with ⟨e,q⟩|⟨k,e,_⟩
  · exact False.elim (q _ (Nat.lt_succ_of_le
      (Nat.le_trans (below a d g i).2 (Nat.add_le_add_right b.1 _)))
      ⟨Nat.le_of_lt b.2,(raw_ok a d g pick _).1 i rfl⟩)
  · rw [e]
    change raw a d g pick j ≠ true
    rw [(raw_ok a d g pick j).2 i b]
    exact Bool.false_ne_true

theorem realizes_repair (pick : Separator) : realizes a d g (repair (raw a d g pick) d) := by
  let w := fixed (raw a d g pick) d
  refine ⟨w,?_⟩
  have p := greedy_allowed (cofinal_window w) a g
  intro i
  induction i with
  | zero =>
    apply Nat.le_antisymm (revised_bound _ _ _ w _)
    exact Nat.le_of_not_gt (fun b => dark_stays a d g pick _ 0 ⟨p.1,b⟩ (p.2.1 0))
  | succ i ih =>
    have u := p.2.2 i
    rw [ih] at u
    apply Nat.le_antisymm (revised_bound _ _ _ w _)
    exact Nat.le_of_not_gt (fun b => dark_stays a d g pick _ (i+1) ⟨u,b⟩ (p.2.1 _))

def build (pick : Separator) : Builder :=
  fun x y z => ⟨_,realizes_repair x y z pick⟩

variable {P Q : Nat → Prop} (p : ∀ i, Decidable (P i)) (q : ∀ i, Decidable (Q i))

def encode (i : Nat) := @ite Nat (P i) (p i) 1 (@ite Nat (Q i) (q i) 2 0)

theorem before (n : Nat) (h : ∀ i, i < n → ¬ P i) (k : ∀ i, i < n → ¬ Q i) :
    revised 0 1 (encode p q) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : encode p q n = 0 :=
      (if_neg (h n (Nat.lt_succ_self n))).trans (if_neg (k n (Nat.lt_succ_self n)))
    rw [revised,if_pos e]
    exact ih (fun i t => h i (Nat.lt_succ_of_lt t)) (fun i t => k i (Nat.lt_succ_of_lt t))

theorem extract {s : Nat → Bool} (u : disjoint P Q) (r : realizes 0 1 (encode p q) s) :
    separates P Q (s 3) := by
  obtain ⟨w,h⟩ := r
  let c := cofinal_window w
  constructor
  · intro i e
    rcases checked p (i+1) with ⟨_,quiet⟩|⟨n,_,_,hit,t⟩
    · exact False.elim (quiet i (Nat.lt_succ_self _) e)
    have y := before p q n t (fun k _ => u i k e)
    have z : encode p q n = 1 := if_pos hit
    have l := (greedy_allowed c 0 (encode p q)).2.1 (n+1)
    rw [h,revised,z,y] at l
    exact l
  · intro i e
    rcases checked q (i+1) with ⟨_,quiet⟩|⟨n,_,_,hit,t⟩
    · exact False.elim (quiet i (Nat.lt_succ_self _) e)
    have y := before p q n (fun k _ a => u k i a e) t
    have z : encode p q n = 2 := (if_neg (fun a => u n i a e)).trans (if_pos hit)
    cases l : s 3 with
    | false => rfl
    | true =>
      have past : greedy s true c 0 (encode p q) n + encode p q n ≤ 3 := by
        rw [h,y,z]
        exact Nat.le_refl _
      have b : greedy s true c 0 (encode p q) (n+1) ≤ 3 :=
        (nextHit _ true _ c).property.2.2 _ past l
      rw [h,revised,z,y] at b
      exact False.elim (Nat.lt_irrefl 3 b)

def separate (b : Builder) : Separator :=
  fun _ _ d e u => ⟨_,extract d e u (b 0 1 (encode d e)).property⟩

theorem uniform_iff : Nonempty Builder ↔ Nonempty Separator :=
  ⟨fun ⟨b⟩ => ⟨separate b⟩,fun ⟨s⟩ => ⟨build s⟩⟩

include p q in
theorem pointwise_lower (b : ∀ g, ∃ s, realizes 0 1 g s) (u : disjoint P Q) :
    (∀ i, ¬ P i) ∨ (∀ i, ¬ Q i) := by
  obtain ⟨s,r⟩ := b (encode p q)
  have h := extract p q u r
  cases l : s 3 with
  | false => exact .inl (fun i z => Bool.false_ne_true (l.symm.trans (h.1 i z)))
  | true => exact .inr (fun i z => Bool.false_ne_true ((h.2 i z).symm.trans l))

#print axioms keeps
#print axioms fixed
#print axioms raw_ok
#print axioms dark_stays
#print axioms realizes_repair
#print axioms build
#print axioms before
#print axioms extract
#print axioms separate
#print axioms uniform_iff
#print axioms pointwise_lower
end Spike.Stack.Twin.Stair.Binary.Wire.Query.Challenge.SplitCost.Matrix.Mixed
