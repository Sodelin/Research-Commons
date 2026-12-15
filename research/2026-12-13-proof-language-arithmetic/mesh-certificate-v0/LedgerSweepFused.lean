import LedgerSweepReport
set_option autoImplicit false
namespace LedgerSweepFused
open ModulusZone (Value)
open CoordinateStocks (Native)
open ArbitraryTag (Table)
open LedgerCrossLayoutCheck (sameExtent rawMass)
open LedgerOverlapSweepClean (next sweep overlaps)
open LedgerSweepCompatibility (equalRow firstUnequal)
open LedgerSweepReport (Result fast oldResult)
open LedgerOverlapWitness (witness diagnose)

def find (f : Nat×Nat → Bool) (p q : Native) (fuel i j : Nat) : Option (Nat×Nat) :=
  match fuel with
  | 0 => none
  | fuel+1 =>
    if i<p.last ∧ j<q.last then
      if 0<rawMass p q i j ∧ f (i,j)=false then some (i,j)
      else find f p q fuel (next p q i j).1 (next p q i j).2
    else none
termination_by structural fuel

/-- Fusing the finite sweep with the first bad predicate does not
    allocate a list of pairs. In the bad branch it does not recurse. -/
theorem fusion (f : Nat×Nat → Bool) (p q : Native) (fuel i j : Nat) :
    find f p q fuel i j=firstUnequal f (sweep p q fuel i j) := by
  induction fuel generalizing i j with
  | zero => rfl
  | succ fuel ih =>
    change (if i<p.last ∧ j<q.last then
      if 0<rawMass p q i j ∧ f (i,j)=false then some (i,j)
      else find f p q fuel (next p q i j).1 (next p q i j).2
      else none) =
      firstUnequal f (if i<p.last ∧ j<q.last then
        if 0<rawMass p q i j then (i,j)::sweep p q fuel (next p q i j).1 (next p q i j).2
        else sweep p q fuel (next p q i j).1 (next p q i j).2 else [])
    by_cases active : i<p.last ∧ j<q.last
    · rw [if_pos active,if_pos active]
      by_cases pos : 0<rawMass p q i j
      · rw [if_pos pos]
        cases e : f (i,j) with
        | false =>
          rw [if_pos ⟨pos,rfl⟩]
          change some (i,j)=(if f (i,j)=true then
            firstUnequal f (sweep p q fuel (next p q i j).1 (next p q i j).2) else some (i,j))
          rw [if_neg (fun h=>Bool.noConfusion (e.symm.trans h))]
        | true =>
          rw [if_neg (fun h=>Bool.noConfusion h.2)]
          change find f p q fuel (next p q i j).1 (next p q i j).2=(if f (i,j)=true then
            firstUnequal f (sweep p q fuel (next p q i j).1 (next p q i j).2) else some (i,j))
          rw [if_pos e]
          exact ih _ _
      rw [if_neg pos,if_neg (fun h=>pos h.1)]
      exact ih _ _
    rw [if_neg active,if_neg active]
    rfl

theorem stops_here (f : Nat×Nat → Bool) (p q : Native) {fuel i j : Nat}
    (iP : i<p.last) (jQ : j<q.last) (pos : 0<rawMass p q i j) (bad : f (i,j)=false) :
    find f p q (fuel+1) i j=some (i,j) := by
  change (if i<p.last ∧ j<q.last then
    if 0<rawMass p q i j ∧ f (i,j)=false then some (i,j)
    else find f p q fuel (next p q i j).1 (next p q i j).2
    else none)=_
  rw [if_pos ⟨iP,jQ⟩,if_pos ⟨pos,bad⟩]

variable {G H : Value → Value → Prop} {p q : Native}

def fastOption (A : Table G p) (B : Table H q) : Option (Nat×Nat) :=
  if sameExtent p q then find (equalRow A B) p q (p.last+q.last) 0 0 else none

theorem exact_option (A : Table G p) (B : Table H q) : fastOption A B=witness (diagnose A B) := by
  unfold fastOption
  rw [fusion]
  exact LedgerSweepReport.option_exact A B

def fastReport (A : Table G p) (B : Table H q) : Result :=
  if sameExtent p q then
    match find (equalRow A B) p q (p.last+q.last) 0 0 with
    | some z => .firstMismatch z
    | none => .accepted
  else .incompatibleExtent

theorem exact_report (A : Table G p) (B : Table H q) : fastReport A B=oldResult (diagnose A B) := by
  unfold fastReport
  rw [fusion]
  have e := LedgerSweepReport.result_exact A B
  unfold LedgerSweepReport.fastResult fast at e
  by_cases yes : sameExtent p q=true
  · rw [if_pos yes] at e ⊢
    rw [if_pos yes] at e
    exact e
  rw [if_neg yes] at e ⊢
  exact e

namespace Fixture
open LedgerCheckerTagGap (L R)
theorem computational :
    fastOption L R=some (0,0) ∧ fastReport L R=Result.firstMismatch (0,0) :=
  ⟨by decide,rfl⟩
#print axioms computational
end Fixture

#print axioms find
#print axioms fusion
#print axioms stops_here
#print axioms exact_option
#print axioms exact_report
end LedgerSweepFused
