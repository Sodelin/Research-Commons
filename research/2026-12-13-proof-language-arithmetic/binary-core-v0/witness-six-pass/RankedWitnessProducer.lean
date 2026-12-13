import Init

namespace RankedWitness

inductive Local {S : Type} (W : S → Type) (rank : S → Nat) : S → Type where
  | done {s} : W s → Local W rank s
  | next {s} (t : S) : rank t < rank s → (W t → W s) → Local W rank s

structure Engine (S : Type) (W : S → Type) where
  rank : S → Nat
  act : (s : S) → Local W rank s

def run {S : Type} {W : S → Type} (E : Engine S W) :
    (fuel : Nat) → (s : S) → Option (Nat × W s)
  | 0, _ => none
  | fuel+1, s =>
    match E.act s with
    | .done w => some (0,w)
    | .next t _ lift => (run E fuel t).map (fun p => (p.1+1,lift p.2))

theorem succeeds {S : Type} {W : S → Type} (E : Engine S W)
    (fuel : Nat) (s : S) (h : E.rank s < fuel) :
    ∃ k w, run E fuel s=some (k,w) ∧ k ≤ E.rank s := by
  induction fuel generalizing s with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases he : E.act s with
    | done w =>
      refine ⟨0,w, ?_,Nat.zero_le _⟩
      simp [run,he]
    | next t d lift =>
      obtain ⟨k,w,eq,hk⟩ := ih t (Nat.lt_of_lt_of_le d (Nat.le_of_lt_succ h))
      refine ⟨k+1,lift w,?_,Nat.le_trans (Nat.succ_le_succ hk) d⟩
      simp [run,he,eq]

theorem has_result {S : Type} {W : S → Type} (E : Engine S W) (s : S) :
    (run E (E.rank s+1) s).isSome = true := by
  obtain ⟨k,w,e,_⟩ := succeeds E (E.rank s+1) s (Nat.lt_succ_self _)
  simp [e]

/-- The witness is obtained by executing the option-producing program, not extracting
    a value by choice from the existence proof. -/
def solve {S : Type} {W : S → Type} (E : Engine S W) (s : S) : W s :=
  ((run E (E.rank s+1) s).get (has_result E s)).2

def chain : Engine Nat (fun _ => Unit) where
  rank n := n
  act
    | 0 => .done ()
    | n+1 => .next n (Nat.lt_succ_self _) id

theorem chain_sharp (n : Nat) : run chain (n+1) n=some (n,()) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run chain (n+1) n).map (fun p => (p.1+1,p.2)) = _
    rw [ih]
    rfl

theorem chain_short (n : Nat) : run chain n n = none := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run chain n n).map (fun p => (p.1+1,p.2)) = _
    rw [ih]
    rfl

/-- Each local step strictly decreases in the reversed natural order,
    but that order is not a well-founded ranking. -/
def reverseLt (a b : Nat) : Prop := b < a
def drift (n : Nat) : Nat := n+1
theorem drift_declines (n : Nat) : reverseLt (drift n) n := Nat.lt_succ_self n

def runDrift : Nat → Nat → Option Unit
  | 0, _ => none
  | k+1, n => runDrift k (drift n)

theorem drift_never_produces (fuel n : Nat) : runDrift fuel n = none := by
  induction fuel generalizing n with
  | zero => rfl
  | succ k ih => exact ih (drift n)

theorem reverse_not_accessible (n : Nat) : ¬ Acc reverseLt n := by
  intro H
  induction H with
  | intro x h ih => exact ih (drift x) (drift_declines x)

/-- Ranking constraints can hold vacuously at a dead state with no witness. -/
theorem rank_without_local_is_no_producer :
    (∀ _ _ : Unit, False → 0 < (0 : Nat)) ∧ ¬ Nonempty Empty :=
  ⟨fun _ _ h => False.elim h, fun ⟨h⟩ => Empty.elim h⟩

#print axioms succeeds
#print axioms solve
#print axioms chain_sharp
#print axioms chain_short
#print axioms drift_never_produces
#print axioms reverse_not_accessible
#print axioms rank_without_local_is_no_producer
end RankedWitness
