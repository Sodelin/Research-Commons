import TurnDrain
set_option autoImplicit false
namespace TurnFlux.Pivot.Batch.Address
open CircleChart (Vertex UnitVertex)
variable {S : Type} {F : Nat → Vertex} {n i : Nat}
variable {f : Poll S} {s t : S} {xs : Tape}

-- This is the entire retained numeric payload. No polling source, transcript
-- or unit-test loop is consulted again by queries.
structure ReadyBank where
  top : Nat
  bank : Bank Vertex (plan top).1
  units : ∀ i, i≤top → UnitVertex (source bank i)

def ReadyBank.query (a : ReadyBank) (k : Int) := solveFast a.units k

def prepare (xs : Tape) (p : Units xs) : (m : Nat) → xs.length=m → Option ReadyBank
  | 0, _ => none
  | n+1, e =>
    let a := (ingest n xs e).snapshot
    some ⟨n,a.bank,fun i h => (a.agree i h) ▸ p i (e.symm ▸ Nat.succ_le_succ h)⟩

theorem prepare_report (p : Units xs) (e : xs.length=n+1)
    (r : EqualOn n (input xs) F) (c : ∀ i, i≤n → UnitVertex (F i)) :
    ∃ b, prepare xs p (n+1) e=some b ∧ b.top=n ∧ ∀ k, b.query k=solveFast c k := by
  exact ⟨_,rfl,rfl,fun k => tape_report xs e r c k⟩

def compile (v : Live f) : Option ReadyBank :=
  let z := drain f v
  if e : z.ok=true then prepare z.tape ((screened v).mp e) z.count z.size else none

private theorem present_iff (p : Units xs) (m : Nat) (e : xs.length=m) :
    (∃ b, prepare xs p m e=some b) ↔ 0<m ∧ Units xs := by
  cases m with
  | zero =>
    constructor
    · rintro ⟨b,h⟩;cases h
    exact fun h => False.elim (Nat.not_lt_zero _ h.1)
  | succ n => exact ⟨fun _ => ⟨Nat.succ_pos _,p⟩,fun _ => ⟨_,rfl⟩⟩

private theorem same_size (p : Units xs) (m : Nat) (d : xs.length=m) (e : xs.length=n+1) :
    prepare xs p m d=prepare xs p (n+1) e := by
  subst m
  exact (show ∀ r, ∀ u : xs.length=r, prepare xs p xs.length rfl=prepare xs p r u from
    by rintro _ rfl; rfl) _ e

theorem loaded_iff (v : Live f) :
    (∃ b, compile v = some b) ↔ 0<(drain f v).count ∧ Units (drain f v).tape := by
  unfold compile
  dsimp only
  by_cases e : (drain f v).ok=true
  · rw [dif_pos e]
    exact present_iff ((screened v).mp e) _ _
  · rw [dif_neg e]
    constructor
    · rintro ⟨b,h⟩;cases h
    exact fun h => False.elim (e ((screened v).mpr h.2))

theorem sentinel (v : Live f) (a : Ended f v.val xs t) (e : xs.length=n+1)
    (r : EqualOn n (input xs) F) (c : ∀ i, i≤n → UnitVertex (F i)) :
    ∃ b, compile v = some b ∧ b.top=n ∧ ∀ k, b.query k=solveFast c k := by
  obtain ⟨z,_,_,_⟩ := drained v a
  have p : Units xs := by
    intro i u
    rw [e] at u
    exact (r i (Nat.le_of_lt_succ u)).symm ▸ c i (Nat.le_of_lt_succ u)
  have g : (drain f v).ok=true := (screened v).mpr (z.symm ▸ p)
  unfold compile
  dsimp only
  rw [dif_pos g]
  subst xs
  rw [same_size _ _ _ e]
  exact prepare_report ((screened v).mp g) e r c

def pollTape : Poll Tape
  | [] => none
  | v::ys => some (v,ys)

theorem fromTape (xs : Tape) : Ended pollTape xs xs [] := by
  induction xs with
  | nil => exact .stop rfl
  | cons _ _ ih => exact .more rfl ih

-- No length argument or runtime length traversal.
def openTape (xs : Tape) := compile (f:=pollTape) ⟨xs,(fromTape xs).stops⟩

theorem openTape_report (e : xs.length=n+1) (r : EqualOn n (input xs) F)
    (c : ∀ i, i≤n → UnitVertex (F i)) :
    ∃ b, openTape xs=some b ∧ b.top=n ∧ ∀ k, b.query k=solveFast c k :=
  sentinel (f:=pollTape) ⟨xs,(fromTape xs).stops⟩ (fromTape xs) e r c

private def demo (xs : Tape) :=
  match openTape xs with
  | none => none
  | some b => some (b.top, (b.query 1).report.result,(b.query 2).report.result)

#eval (demo [],demo [⟨(0,0),1,by decide⟩],demo [RealTurn.one],
  demo [TurnFlux.walk 0,TurnFlux.walk 1,TurnFlux.walk 2,TurnFlux.walk 3])

#print axioms prepare_report
#print axioms loaded_iff
#print axioms sentinel
#print axioms fromTape
#print axioms openTape_report
end TurnFlux.Pivot.Batch.Address
