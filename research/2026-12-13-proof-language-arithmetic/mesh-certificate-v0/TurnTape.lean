import TurnSnapshot
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)
variable {n i j t h d m : Nat} {F : Nat → Vertex} {k : Int}
variable {A S : Type}
variable {G : Nat → Vertex} {r u a b l : Nat} {ts : Forest h d}

-- A stateful source with a known number of coordinates. The fallback
-- handles an empty list in the raw transition only; 'present' excludes it.
abbrev Tape := List Vertex

def pull (_ : Nat) : Tape → Vertex × Tape
  | [] => (RealTurn.one,[])
  | v::xs => (v,xs)

def cursor (xs : Tape) : Nat → Tape
  | 0 => xs
  | i+1 => (pull i (cursor xs i)).2

def input (xs : Tape) (i : Nat) := (pull i (cursor xs i)).1

theorem advance_cursor (x : Vertex) (xs : Tape) (i : Nat) :
    cursor (x::xs) (i+1)=cursor xs i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [cursor,ih];rfl

theorem present (xs : Tape) (h : i<xs.length) :
    cursor xs i=input xs i :: cursor xs (i+1) := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ h)
    | cons => rfl
  | succ i ih =>
    cases xs with
    | nil => exact False.elim (Nat.not_lt_zero _ h)
    | cons x xs =>
      unfold input
      rw [advance_cursor,advance_cursor]
      exact ih xs (Nat.lt_of_succ_lt_succ h)

theorem exhausted (xs : Tape) : cursor xs xs.length=[] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change cursor (x::xs) (xs.length+1) = []
    rw [advance_cursor,ih]

-- n+1 supplied to avoid computing length at run time.
def ingest (n : Nat) (xs : Tape) (_ : xs.length=n+1) : Loaded Tape n (input xs) :=
  receive n (cursor xs) pull (fun _ _ => rfl)

theorem tape_ok (xs : Tape) (u : xs.length=n+1) :
    let a := ingest n xs u
    a.calls=n+1 ∧ a.rest=[] ∧ a.forks=width (depth n) ∧
    (∀ i, i≤n → cursor xs i=source a.snapshot.bank i :: cursor xs (i+1)) ∧
    ∀ c k, a.snapshot.run c k=solveFast c k := by
  obtain ⟨v,w,y,z⟩ := received (F:=input xs) n (cursor xs) pull (fun _ _ => rfl)
  refine ⟨v,y.trans (u ▸ exhausted xs),w,?_,z⟩
  intro i h
  rw [←(ingest n xs u).snapshot.agree i h]
  exact present xs (u.symm ▸ Nat.succ_le_succ h)

-- Compare to ANY reporting oracle with the same finite tape; arbitrary
-- values beyond the active prefix cannot change a field or a count.
theorem tape_report (xs : Tape) (u : xs.length=n+1)
    (e : EqualOn n (input xs) F)
    (c : ∀ i, i≤n → UnitVertex (F i)) (k : Int) :
    (ingest n xs u).snapshot.run (fun i h => (e i h).symm ▸ c i h) k=solveFast c k :=
  (run_eq _ _ _).trans (audit_eq e _ c k)

private def bent : Tape := [TurnFlux.walk 0,TurnFlux.walk 1,TurnFlux.walk 2,TurnFlux.walk 3]

private theorem bent_ok : ∀ i, i≤3 → UnitVertex (input bent i) := by
  intro i u
  rcases up_to_3 u with rfl|rfl|rfl|rfl <;> rfl

-- Two different query levels reuse exactly the same coordinate bank.
#eval
  let a := ingest 3 bent rfl
  (a.calls,a.forks,a.rest.length,(a.snapshot.run bent_ok 1).report,
    (a.snapshot.run bent_ok 2).report)

#print axioms advance_cursor
#print axioms present
#print axioms exhausted
#print axioms tape_ok
#print axioms tape_report
end TurnFlux.Pivot.Batch.Address
