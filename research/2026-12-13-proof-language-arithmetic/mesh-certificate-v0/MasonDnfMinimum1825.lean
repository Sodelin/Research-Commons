import MasonDnfMinimumReduction1825
set_option autoImplicit false
namespace CoefficientPole.MasonDnfMinimum
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr dnf)
open MasonBooleanExpression1750 (run)
open MasonCoefficientBooleanBridge (AtomModel Respects coeffModel)
open MasonGlobalSeparator (differs differs_exact)
open MasonFullAtomUniverse (atoms pool truthRows projected)
open MasonDnfMinimumReduction (candidates completeness candidate_count candidate_sublist clause_in_pool)
open MasonSeparatorClassMinimum (project)
open MasonClausePrune (mapped_mem hit)
open MasonSparseSeparator (run_recode)
open MasonFiniteSeparatorMinimum (search)
open MasonSeparatorVerifier (Payload)

private theorem truth_recode {s t : Row→Bool} (H : ∀ p,s p=t p) (X : List Row) :
    truthRows s X=truthRows t X := by
  induction X with
  | nil => rfl
  | cons x X ih => rw [truthRows,truthRows,H x,ih]

private theorem mask_eq (M : AtomModel) (a X : List Row) :
    truthRows (MasonComputedSeparator.witness M a) X=project M a X := by
  induction X with
  | nil => rfl
  | cons p X ih => rw [truthRows,project,ih]

theorem candidate_exact_cost (M : AtomModel) (A B : Expr)
    (xs : List Row) (I : xs∈candidates M A B) :
    projected M (MasonComputedSeparator.witness M xs) A B=xs := by
  obtain ⟨a,J,E⟩ := (mapped_mem _ _ _).mp I
  have H : MasonSeparatorClassMinimum.IncludedSupport M a (pool M A B) := by
    cases List.mem_append.mp J with
    | inl J => exact clause_in_pool M A a _ J (fun _ H=>List.mem_append.mpr (.inl H))
    | inr J => exact clause_in_pool M B a _ J (fun _ H=>List.mem_append.mpr (.inr H))
  rw [E]
  exact (truth_recode (MasonSeparatorClassMinimum.valuation_exact M a (pool M A B) H) _).trans
    (mask_eq M a (pool M A B))

structure Minimum (M : AtomModel) (A B : Expr) where
  rows : List Row
  fromClause : rows∈candidates M A B
  separates : differs M A B rows=true
  least : ∀ t,Respects M t → run t A≠run t B → rows.length≤(projected M t A B).length

theorem Minimum.validPool {M : AtomModel} {A B : Expr} (R : Minimum M A B) :
    R.rows.Sublist (pool M A B) := candidate_sublist _ _ _ _ R.fromClause

theorem Minimum.cost {M : AtomModel} {A B : Expr} (R : Minimum M A B) :
    (projected M (MasonComputedSeparator.witness M R.rows) A B).length=R.rows.length :=
  congrArg List.length (candidate_exact_cost M A B _ R.fromClause)

inductive Verdict (M : AtomModel) (A B : Expr) where
  | same : MasonTreeModelCheck.SameTruth M A B → Verdict M A B
  | best : Minimum M A B → Verdict M A B

private theorem sameFromNone (M : AtomModel) (A B : Expr)
    (N : ∀ q,q∈candidates M A B → differs M A B q=false) :
    MasonTreeModelCheck.SameTruth M A B := by
  intro t T
  cases h : decide (run t A=run t B) with
  | true => exact of_decide_eq_true h
  | false =>
    obtain ⟨xs,I,E,_⟩ := completeness M A B t T (of_decide_eq_false h)
    cases (N xs I).symm.trans E

/-- Global minimum over both directions, obtained by one candidate scan
    over the produced DNF clauses of the two trees, not a powerset scan. -/
def audit (M : AtomModel) (A B : Expr) : Verdict M A B :=
  match search (differs M A B) (candidates M A B) with
  | .none N => .same (sameFromNone M A B N)
  | .best p I H J =>
    .best ⟨p,I,H,fun t T E=>by
      obtain ⟨q,Q,h,L⟩ := completeness M A B t T E
      exact Nat.le_trans (J q Q h) (List.Sublist.length_le L)⟩

def Verdict.payload {M : AtomModel} {A B : Expr} : Verdict M A B→Option Payload
  | .same _ => none
  | .best R => some (run (MasonComputedSeparator.witness M R.rows) A,R.rows)

theorem fixtures :
    (audit coeffModel (.join (.meet (.atom [2]) (.atom [3])) (.atom [5])) .bottom).payload=some (true,[[5]]) ∧
    (audit coeffModel (.atom [5]) .top).payload=some (false,[]) ∧
    (audit coeffModel (.meet (.atom [5]) .top) (.atom [5])).payload=none :=
  ⟨rfl,rfl,rfl⟩

#print axioms candidate_exact_cost
#print axioms Minimum.validPool
#print axioms audit
#print axioms fixtures
end CoefficientPole.MasonDnfMinimum
