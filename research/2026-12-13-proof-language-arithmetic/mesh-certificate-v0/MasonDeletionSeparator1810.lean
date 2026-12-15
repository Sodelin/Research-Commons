import MasonSparseSeparator1810
set_option autoImplicit false
namespace CoefficientPole.MasonDeletionSeparator
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr)
open MasonCoefficientBooleanBridge (AtomModel coeffModel)
open MasonSeparatorVerifier (Payload check)
open MasonSparseSeparator (compress length_bound)

structure Result where
  rows : List Row
  probes : Nat

/-- Probe deleting one retained support row at each step. Use only the
    exact evaluator verifier on the two original trees. Count calls to
    that verifier, not its internal Boolean operation costs. -/
def trimAux (M : AtomModel) (A B : Expr) (d : Bool) (kept : List Row) : List Row→Result
  | [] => ⟨kept,0⟩
  | p::ps =>
    let S := if check M A B (d,kept++ps) then trimAux M A B d kept ps
             else trimAux M A B d (kept++[p]) ps
    ⟨S.rows,S.probes+1⟩

theorem valid (M : AtomModel) (A B : Expr) (d : Bool) (kept rest : List Row)
    (H : check M A B (d,kept++rest)=true) :
    check M A B (d,(trimAux M A B d kept rest).rows)=true := by
  induction rest generalizing kept with
  | nil =>
    rw [List.append_nil] at H
    exact H
  | cons p ps ih =>
    cases E : check M A B (d,kept++ps) with
    | true =>
      rw [trimAux,E]
      exact ih kept E
    | false =>
      rw [trimAux,E]
      have K : check M A B (d,(kept++[p])++ps)=true := by
        rw [List.append_assoc]
        exact H
      exact ih (kept++[p]) K

theorem probes_exact (M : AtomModel) (A B : Expr) (d : Bool) (kept rest : List Row) :
    (trimAux M A B d kept rest).probes=rest.length := by
  induction rest generalizing kept with
  | nil => rfl
  | cons p ps ih =>
    cases E : check M A B (d,kept++ps) with
    | true => rw [trimAux,E]; exact congrArg Nat.succ (ih kept)
    | false => rw [trimAux,E]; exact congrArg Nat.succ (ih (kept++[p]))

theorem result_bound (M : AtomModel) (A B : Expr) (d : Bool) (kept rest : List Row) :
    (trimAux M A B d kept rest).rows.length≤kept.length+rest.length := by
  induction rest generalizing kept with
  | nil => exact (Nat.add_zero _).symm ▸ Nat.le_refl _
  | cons p ps ih =>
    cases E : check M A B (d,kept++ps) with
    | true =>
      rw [trimAux,E]
      exact Nat.le_trans (ih kept) (Nat.le_succ _)
    | false =>
      rw [trimAux,E]
      have H := ih (kept++[p])
      rw [List.length_append] at H
      change _ ≤ (kept.length+1)+ps.length at H
      rw [Nat.add_assoc,Nat.add_comm 1 ps.length,←Nat.add_assoc] at H
      exact H

def slim (M : AtomModel) (A B : Expr) (p : Payload) : Result :=
  trimAux M A B p.1 [] (compress M p).2

theorem slim_valid (M : AtomModel) (A B : Expr) (p : Payload) (H : check M A B p=true) :
    check M A B (p.1,(slim M A B p).rows)=true :=
  valid M A B p.1 [] (compress M p).2 ((MasonSparseSeparator.check_exact M A B p).trans H)

theorem slim_budget (M : AtomModel) (A B : Expr) (p : Payload) :
    (slim M A B p).probes=(compress M p).2.length ∧
    (slim M A B p).rows.length≤(slim M A B p).probes ∧
    (slim M A B p).probes≤p.2.length := by
  have H := probes_exact M A B p.1 [] (compress M p).2
  have R := result_bound M A B p.1 [] (compress M p).2
  rw [List.length_nil,Nat.zero_add] at R
  exact ⟨H,H.symm ▸ R,H ▸ length_bound M p.2⟩

theorem fixture :
    (slim coeffModel (.atom [1,1]) .bottom (true,[[1,1],[2]])).rows=[[1,1]] ∧
    (slim coeffModel (.atom [1,1]) .bottom (true,[[1,1],[2]])).probes=2 := ⟨rfl,rfl⟩

#print axioms valid
#print axioms probes_exact
#print axioms result_bound
#print axioms slim_valid
#print axioms slim_budget
#print axioms fixture
end CoefficientPole.MasonDeletionSeparator
