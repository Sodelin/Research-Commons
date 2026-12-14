import Lean

namespace OlderDAG

universe u v
variable {A : Type u} {V : Type v}

inductive Raw (A : Type u) where
  | atom (payload : A)
  | pair (left right : Nat)

inductive Row (A : Type u) (n : Nat) where
  | atom (payload : A)
  | pair (left right : Fin n)

inductive Tape (A : Type u) : Nat → Type u
  | nil : Tape A 0
  | snoc : Tape A n → Row A n → Tape A (n+1)

def eraseRow : Row A n → Raw A
  | .atom a => .atom a
  | .pair i j => .pair i.val j.val

-- The newest row is at the head; references are oldest-first zero-based levels.
def erase : Tape A n → List (Raw A)
  | .nil => []
  | .snoc t r => eraseRow r :: erase t

def legalRow (n : Nat) : Raw A → Prop
  | .atom _ => True
  | .pair i j => i < n ∧ j < n

def legal : List (Raw A) → Prop
  | [] => True
  | r :: rs => legalRow rs.length r ∧ legal rs

def parseRow (n : Nat) : Raw A → Option (Row A n)
  | .atom a => some (.atom a)
  | .pair i j =>
    if hi : i < n then
      if hj : j < n then some (.pair ⟨i,hi⟩ ⟨j,hj⟩) else none
    else none

def parse : (rs : List (Raw A)) → Option (Tape A rs.length)
  | [] => some .nil
  | r :: rs => do
    let t ← parse rs
    let a ← parseRow rs.length r
    pure (.snoc t a)

theorem parseRow_readback {r : Raw A} {x : Row A n} (h : parseRow n r = some x) :
    eraseRow x = r := by
  cases r with
  | atom a =>
    have tx : Row.atom a = x := Option.some.inj h
    rw [← tx]
    rfl
  | pair i j =>
    by_cases hi : i < n <;> by_cases hj : j < n <;> simp [parseRow,hi,hj] at h
    subst x
    rfl

theorem row_iff (n : Nat) (r : Raw A) :
    (∃ a, parseRow n r = some a) ↔ legalRow n r := by
  cases r with
  | atom a => simp [parseRow, legalRow]
  | pair i j =>
    by_cases hi : i < n <;> by_cases hj : j < n <;> simp [parseRow,legalRow,hi,hj]

theorem parse_readback {rs : List (Raw A)} {t : Tape A rs.length}
    (h : parse rs = some t) : erase t = rs := by
  induction rs with
  | nil =>
    have tx : Tape.nil = t := Option.some.inj h
    rw [← tx]
    rfl
  | cons r rs ih =>
    cases ht : parse rs with
    | none => simp [parse,ht] at h
    | some t0 =>
      cases hr : parseRow rs.length r with
      | none => simp [parse,ht,hr] at h
      | some r0 =>
        simp [parse,ht,hr] at h
        subst t
        simp only [erase, parseRow_readback hr, ih ht]

theorem parse_iff (rs : List (Raw A)) :
    (∃ t, parse rs = some t) ↔ legal rs := by
  induction rs with
  | nil => simp [parse, legal]
  | cons r rs ih =>
    constructor
    · rintro ⟨t,h⟩
      cases ht : parse rs with
      | none => simp [parse,ht] at h
      | some t0 =>
        cases hr : parseRow rs.length r with
        | none => simp [parse,ht,hr] at h
        | some r0 => exact ⟨(row_iff _ _).1 ⟨_,hr⟩, ih.1 ⟨_,ht⟩⟩
    · intro h
      obtain ⟨t,ht⟩ := ih.2 h.2
      obtain ⟨a,ha⟩ := (row_iff _ _).2 h.1
      exact ⟨.snoc t a, by simp [parse,ht,ha]⟩

structure Engine (A : Type u) (V : Type v) where
  atom : A → Option V
  pair : V → V → Option V

def executeRow (E : Engine A V) (v : Vector V n) : Row A n → Option V
  | .atom a => E.atom a
  | .pair i j => E.pair (v.get i) (v.get j)

-- One stored result per row. References reuse old table entries, not proof syntax.
def execute (E : Engine A V) : (t : Tape A n) → Option (Vector V n)
  | .nil => some ⟨#[], rfl⟩
  | .snoc t a => do
    let v ← execute E t
    let w ← executeRow E v a
    pure (v.push w)

theorem older_lookup {B : Type v} (v : Vector B n) (w : B) (i : Fin n) :
    (v.push w)[i.val] = v[i.val] :=
  Vector.getElem_push_lt i.isLt

theorem newest_lookup {B : Type v} (v : Vector B n) (w : B) :
    (v.push w)[n] = w :=
  Vector.getElem_push_eq

theorem exact_local_scope (E : Engine A V) (x y : Vector V n) (i j : Fin n)
    (hi : x.get i = y.get i) (hj : x.get j = y.get j) :
    executeRow E x (.pair i j) = executeRow E y (.pair i j) := by
  simp [executeRow,hi,hj]

-- Instantiate V with this subtype to ensure every retained table item is a
-- proof-labelled judgment; only the rule engine can supply new evidence.
abbrev Certified {J : Type v} (holds : J → Prop) := {j // holds j}

def check (E : Engine A V) (rs : List (Raw A)) : Option (Vector V rs.length) :=
  match parse rs with
  | none => none
  | some t => execute E t

theorem result_is_certified {J : Type v} {holds : J → Prop}
    {E : Engine A (Certified holds)} {rs : List (Raw A)}
    {tab : Vector (Certified holds) rs.length}
    (_checked : check E rs = some tab) (i : Fin rs.length) :
    holds (tab.get i).val :=
  (tab.get i).property

private def tally : Engine Nat Nat :=
  ⟨some, fun a b => some (a+b)⟩

private def diamond : List (Raw Nat) :=
  [.pair 2 1, .pair 1 1, .pair 0 0, .atom 1]

theorem diamond_exact : (check tally diamond).map Vector.toArray = some #[1,2,4,6] := rfl
theorem rejects_self : check tally [.pair 1 0, .atom 1] = none := rfl
theorem rejects_forward : check tally [.pair 0 1, .atom 1, .pair 0 0] = none := rfl
theorem rejects_missing : check tally [.pair 0 0] = none := rfl

end OlderDAG

#print axioms OlderDAG.parse_readback
#print axioms OlderDAG.parse_iff
#print axioms OlderDAG.exact_local_scope
#print axioms OlderDAG.result_is_certified
#print axioms OlderDAG.diamond_exact
#print axioms OlderDAG.rejects_self
#print axioms OlderDAG.rejects_forward
#print axioms OlderDAG.rejects_missing

namespace OlderDAG

universe u v
variable {A : Type u} {V : Type v} {n : Nat}

theorem local_scope_exact (x y : Vector V n) (i j : Fin n) :
    (∀ E : Engine A V, executeRow E x (.pair i j) = executeRow E y (.pair i j)) ↔
      x.get i = y.get i ∧ x.get j = y.get j := by
  constructor
  · intro h
    have li := h ⟨fun _ => none, fun a _ => some a⟩
    have rj := h ⟨fun _ => none, fun _ b => some b⟩
    exact ⟨Option.some.inj li, Option.some.inj rj⟩
  · rintro ⟨hi,hj⟩ E
    exact exact_local_scope E x y i j hi hj

theorem execute_snoc_iff (E : Engine A V) (t : Tape A n) (r : Row A n)
    (out : Vector V (n+1)) :
    execute E (.snoc t r) = some out ↔
        ∃ (prior : Vector V n) (last : V),
          execute E t = some prior ∧ executeRow E prior r = some last ∧
            out = prior.push last := by
  constructor
  · intro h
    cases h₀ : execute E t with
    | none => simp [execute,h₀] at h
    | some prior =>
      cases h₁ : executeRow E prior r with
      | none => simp [execute,h₀,h₁] at h
      | some last =>
        exact ⟨prior,last,rfl,h₁,(by simpa [execute,h₀,h₁] using h.symm)⟩
  · rintro ⟨prior,last,h₀,h₁,rfl⟩
    simp [execute,h₀,h₁]

theorem check_ref_sound (E : Engine A V) (rs : List (Raw A))
    {out : Vector V rs.length} (h : check E rs = some out) :
    legal rs ∧ ∃ t, parse rs = some t ∧ erase t = rs ∧ execute E t = some out := by
  cases ht : parse rs with
  | none => simp [check,ht] at h
  | some t =>
    exact ⟨(parse_iff rs).1 ⟨t,ht⟩, t, rfl, parse_readback ht, by simpa [check,ht] using h⟩

end OlderDAG

#print axioms OlderDAG.local_scope_exact
#print axioms OlderDAG.execute_snoc_iff
#print axioms OlderDAG.check_ref_sound

namespace OlderDAG.CertifiedEven

def holds (n : Nat) : Prop := n % 2 = 0

def engine : Engine Nat (Certified holds) where
  atom n := if h : n % 2 = 0 then some ⟨n,h⟩ else none
  pair a b := some ⟨a.val + b.val, by
    unfold holds
    rw [Nat.add_mod, a.property, b.property]⟩

private def raw : List (Raw Nat) :=
  [.pair 2 1, .pair 1 1, .pair 0 0, .atom 2]

theorem checked_even_12 :
    (check engine raw).map (fun tab => (tab.get ⟨3, by decide⟩).val) = some 12 := rfl

theorem valid_refs_but_invalid_truth :
    legal ([.pair 0 0, .atom 1] : List (Raw Nat)) ∧
      check engine [.pair 0 0, .atom 1] = none :=
  ⟨⟨⟨by decide,by decide⟩,⟨trivial,trivial⟩⟩, rfl⟩

end OlderDAG.CertifiedEven

#print axioms OlderDAG.CertifiedEven.checked_even_12
#print axioms OlderDAG.CertifiedEven.valid_refs_but_invalid_truth
