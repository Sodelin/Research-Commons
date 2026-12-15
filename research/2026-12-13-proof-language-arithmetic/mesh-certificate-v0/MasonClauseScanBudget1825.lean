import MasonDnfMinimum1825
set_option autoImplicit false
namespace CoefficientPole.MasonClauseScanBudget
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr dnf)
open MasonCoefficientBooleanBridge (AtomModel)
open MasonFiniteSeparatorMinimum (search Search)
open MasonDnfMinimumReduction (candidates candidate_count)

structure Raw {a : Type} where
  best : Option (List a)
  probes : Nat

def choose {a : Type} (q : List a) (s : Option (List a)) (h : Bool) : Option (List a) :=
  if h then
    match s with
    | none => some q
    | some p => if q.length≤p.length then some q else some p
  else s

/-- Instrumented exact replay: one Boolean predicate invocation for each
    visited candidate, including rejected and tied candidates. -/
def scan {a : Type} (accept : List a→Bool) : List (List a)→Raw (a:=a)
  | [] => ⟨none,0⟩
  | q::qs =>
    let S := scan accept qs
    ⟨choose q S.best (accept q),S.probes+1⟩

def raw {a : Type} {accept : List a→Bool} {X : List (List a)} :
    Search accept X→Option (List a)
  | .none _ => none
  | .best p _ _ _ => some p

theorem probes_exact {a : Type} (accept : List a→Bool) (X : List (List a)) :
    (scan accept X).probes=X.length := by
  induction X with
  | nil => rfl
  | cons q qs ih => exact congrArg Nat.succ ih

theorem exact_replay {a : Type} (accept : List a→Bool) (X : List (List a)) :
    (scan accept X).best=raw (search accept X) := by
  induction X with
  | nil => rfl
  | cons q qs ih =>
    change choose q (scan accept qs).best (accept q)=raw (search accept (q::qs))
    rw [ih,search]
    split
    · rename_i v n H
      rw [H]
      by_cases E : accept q=true
      · simp only [choose,raw,E,if_pos,dif_pos]
      · simp only [choose,raw,E,if_neg,dif_neg]; rfl
    · rename_i v p J K B H
      rw [H]
      by_cases E : accept q=true
      · by_cases L : q.length≤p.length
        · simp only [choose,raw,E,L,if_pos,dif_pos]
        · simp only [choose,raw,E,L,if_pos,if_neg,dif_pos,dif_neg]; rfl
      · simp only [choose,raw,E,if_neg,dif_neg]; rfl

theorem candidate_probes (M : AtomModel) (A B : Expr) :
    (scan (MasonGlobalSeparator.differs M A B) (candidates M A B)).probes =
      (dnf A).length+(dnf B).length :=
  (probes_exact _ _).trans (candidate_count M A B)

#print axioms probes_exact
#print axioms exact_replay
#print axioms candidate_probes
end CoefficientPole.MasonClauseScanBudget
