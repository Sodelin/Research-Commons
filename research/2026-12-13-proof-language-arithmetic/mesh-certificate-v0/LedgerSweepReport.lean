import LedgerSweepFirst
set_option autoImplicit false
namespace LedgerSweepReport
open ModulusZone (Value)
open CoordinateStocks (Native SameInterval)
open ArbitraryTag (Table)
open LedgerCrossLayoutCheck (sameExtent extent_iff rawMass pair check check_iff)
open LedgerOverlapSweepClean (overlaps)
open LedgerSweepCompatibility (firstUnequal equalRow checkSweep matches_nested)
open LedgerOverlapWitness (Report diagnose witness returned)

variable {G H : Value → Value → Prop} {p q : Native}

def fast (A : Table G p) (B : Table H q) : Option (Nat×Nat) :=
  if sameExtent p q then firstUnequal (equalRow A B) (overlaps p q) else none

private theorem none_pass {A : Table G p} {B : Table H q} (r : Report A B)
    (s : sameExtent p q=true) : witness r=none ↔ check A B=true := by
  cases r with
  | accepted yes => exact ⟨fun _=>yes,fun _=>rfl⟩
  | extentMismatch no => exact False.elim (Bool.noConfusion (no.symm.trans s))
  | firstMismatch e i j hi hj pos neq earlierRow earlierCell =>
    constructor
    · intro wrong
      exact False.elim (Option.noConfusion wrong)
    intro yes
    obtain ⟨s',law⟩ := (check_iff A B).mp yes
    exact False.elim (neq (law i hi j hj pos))

private theorem wrong_extent {A : Table G p} {B : Table H q} (r : Report A B)
    (e : sameExtent p q=false) : witness r=none := by
  cases r with
  | accepted yes =>
    obtain ⟨s,_⟩ := (check_iff A B).mp yes
    exact False.elim (Bool.noConfusion (e.symm.trans (extent_iff.mpr s)))
  | extentMismatch => rfl
  | firstMismatch s => exact False.elim (Bool.noConfusion (e.symm.trans (extent_iff.mpr s)))

theorem fast_pass (A : Table G p) (B : Table H q) (s : sameExtent p q=true) :
    fast A B=none ↔ check A B=true := by
  rw [←matches_nested A B]
  unfold fast checkSweep
  rw [if_pos s,if_pos s]
  cases h : firstUnequal (equalRow A B) (overlaps p q) with
  | none => exact ⟨fun _=>rfl,fun _=>rfl⟩
  | some z => exact ⟨fun e=>Option.noConfusion e,fun e=>Bool.noConfusion e⟩

theorem option_exact (A : Table G p) (B : Table H q) :
    fast A B=witness (diagnose A B) := by
  cases s : sameExtent p q with
  | false =>
    have e := wrong_extent (diagnose A B) s
    unfold fast
    rw [if_neg (fun h=>Bool.noConfusion (s.symm.trans h)),e]
  | true =>
    cases f : fast A B with
    | none => exact ((none_pass (diagnose A B) s).mpr ((fast_pass A B s).mp f)).symm
    | some z =>
      cases d : witness (diagnose A B) with
      | none => exact False.elim (Option.noConfusion (f.symm.trans
          ((fast_pass A B s).mpr ((none_pass (diagnose A B) s).mp d))))
      | some k =>
        obtain ⟨i,j⟩ := z
        obtain ⟨a,b⟩ := k
        have u : firstUnequal (equalRow A B) (overlaps p q)=some (i,j) := by
          unfold fast at f
          rw [if_pos s] at f
          exact f
        obtain ⟨e,g⟩ := LedgerSweepFirst.reports_same (diagnose A B) u d
        rw [e,g]

theorem earliest (A : Table G p) (B : Table H q) {i j : Nat}
    (h : fast A B=some (i,j)) :
    SameInterval p q ∧ i<p.last ∧ j<q.last ∧ 0<rawMass p q i j ∧
    A.val i*B.S≠B.val j*A.S ∧
    (∀ a,a<i → ∀ b,b<q.last → pair A B a b=true) ∧
    (∀ b,b<j → pair A B i b=true) :=
  returned (diagnose A B) i j ((option_exact A B).symm.trans h)

inductive Result where
  | incompatibleExtent
  | accepted
  | firstMismatch (address : Nat×Nat)

def fastResult (A : Table G p) (B : Table H q) : Result :=
  if sameExtent p q then
    match fast A B with
    | some z => .firstMismatch z
    | none => .accepted
  else .incompatibleExtent

def oldResult {A : Table G p} {B : Table H q} : Report A B → Result
  | .extentMismatch _ => .incompatibleExtent
  | .accepted _ => .accepted
  | .firstMismatch _ i j _ _ _ _ _ _ => .firstMismatch (i,j)

theorem result_exact (A : Table G p) (B : Table H q) :
    fastResult A B=oldResult (diagnose A B) := by
  rw [show fastResult A B=(if sameExtent p q then
    match witness (diagnose A B) with
    | none => Result.accepted
    | some z => Result.firstMismatch z
    else Result.incompatibleExtent) from by unfold fastResult; rw [option_exact]; cases witness (diagnose A B) <;> rfl]
  generalize diagnose A B = r
  cases r with
  | accepted c =>
    obtain ⟨s,_⟩ := (check_iff A B).mp c
    rw [if_pos (extent_iff.mpr s)]
    rfl
  | extentMismatch no => rw [if_neg (fun h=>Bool.noConfusion (no.symm.trans h))]; rfl
  | firstMismatch s =>
    rw [if_pos (extent_iff.mpr s)]
    rfl

#print axioms fast_pass
#print axioms option_exact
#print axioms earliest
#print axioms result_exact
end LedgerSweepReport
