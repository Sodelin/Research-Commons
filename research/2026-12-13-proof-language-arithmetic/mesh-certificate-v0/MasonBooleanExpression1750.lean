import MasonDominanceClasses1750
set_option autoImplicit false
namespace CoefficientPole.MasonBooleanExpression1750
open MasonExpressionNF (Expr Clauses merge dnf cnf)
open MasonExpressionSubstitution (merge_mem)
open MasonFiniteLattice (Row)
open MasonBooleanClauseSemantics (din cin anyTrue allFalse)
open MasonClauseAntichain (pruneD pruneC)
open MasonClauseClasses (DMatch CMatch)

def run (t : Row→Bool) : Expr→Bool
  | .atom p => t p
  | .bottom => false
  | .top => true
  | .meet A B => run t A && run t B
  | .join A B => run t A || run t B

private theorem true_eq {a b : Bool} (H : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact H.mpr rfl
  · exact (H.mp rfl).symm
  · rfl

private theorem false_eq {a b : Bool} (H : a=false ↔ b=false) : a=b := by
  cases a <;> cases b
  · rfl
  · exact (H.mp rfl).symm
  · exact H.mpr rfl
  · rfl

theorem d_merge (t : Row→Bool) (A B : Clauses) :
    din t (merge A B) = (din t A && din t B) := by
  apply true_eq
  constructor
  · intro H
    obtain ⟨v,V,E⟩ := (anyTrue _ _).mp H
    obtain ⟨a,I,b,J,F⟩ := (merge_mem A B v).mp V
    rw [F,List.all_append] at E
    have U := Bool.and_eq_true_iff.mp E
    exact Bool.and_eq_true_iff.mpr ⟨(anyTrue _ _).mpr ⟨a,I,U.1⟩,(anyTrue _ _).mpr ⟨b,J,U.2⟩⟩
  · intro H
    have U := Bool.and_eq_true_iff.mp H
    obtain ⟨a,I,E⟩ := (anyTrue _ _).mp U.1
    obtain ⟨b,J,F⟩ := (anyTrue _ _).mp U.2
    apply (anyTrue _ _).mpr
    refine ⟨a++b,(merge_mem A B _).mpr ⟨a,I,b,J,rfl⟩,?_⟩
    rw [List.all_append]
    exact Bool.and_eq_true_iff.mpr ⟨E,F⟩

theorem c_merge (t : Row→Bool) (A B : Clauses) :
    cin t (merge A B) = (cin t A || cin t B) := by
  apply false_eq
  constructor
  · intro H
    obtain ⟨v,V,E⟩ := (allFalse _ _).mp H
    obtain ⟨a,I,b,J,F⟩ := (merge_mem A B v).mp V
    rw [F,List.any_append] at E
    exact Bool.or_eq_false_iff.mpr
      ⟨(allFalse _ _).mpr ⟨a,I,fun h=>E (Bool.or_eq_true_iff.mpr (.inl h))⟩,
       (allFalse _ _).mpr ⟨b,J,fun h=>E (Bool.or_eq_true_iff.mpr (.inr h))⟩⟩
  · intro H
    have U := Bool.or_eq_false_iff.mp H
    obtain ⟨a,I,E⟩ := (allFalse _ _).mp U.1
    obtain ⟨b,J,F⟩ := (allFalse _ _).mp U.2
    apply (allFalse _ _).mpr
    refine ⟨a++b,(merge_mem A B _).mpr ⟨a,I,b,J,rfl⟩,?_⟩
    rw [List.any_append]
    exact fun h=>(Bool.or_eq_true_iff.mp h).elim E F

theorem d_run (t : Row→Bool) (A : Expr) : din t (dnf A)=run t A := by
  induction A with
  | atom p =>
    change (t p && true || false)=t p
    cases t p <;> rfl
  | bottom => rfl
  | top => rfl
  | meet A B i j =>
    change din t (merge (dnf A) (dnf B))=(run t A && run t B)
    rw [d_merge,i,j]
  | join A B i j =>
    change din t (dnf A++dnf B)=(run t A || run t B)
    unfold din at *
    rw [List.any_append,i,j]

theorem c_run (t : Row→Bool) (A : Expr) : cin t (cnf A)=run t A := by
  induction A with
  | atom p =>
    change ((t p || false) && true)=t p
    cases t p <;> rfl
  | bottom => rfl
  | top => rfl
  | meet A B i j =>
    change cin t (cnf A++cnf B)=(run t A && run t B)
    unfold cin at *
    rw [List.all_append,i,j]
  | join A B i j =>
    change cin t (merge (cnf A) (cnf B))=(run t A || run t B)
    rw [c_merge,i,j]

/-- Equality on all Boolean valuations of raw atom IDs is enough for exact
    pruned coefficient-class equality; e.g. arbitrary applications of the
    distributive, identity, idempotence, and absorption Boolean equations. -/
theorem dUnique {A B : Expr} (H : ∀ t,run t A=run t B)
    (a : List Row) (P : a∈pruneD (dnf A)) :
    ∃ b,b∈pruneD (dnf B) ∧ DMatch a b ∧ ∀ c,c∈pruneD (dnf B) → DMatch a c → b=c :=
  MasonBooleanClauseSemantics.dBoolean_unique
    (fun t=>(d_run t A).trans ((H t).trans (d_run t B).symm)) a P

theorem cUnique {A B : Expr} (H : ∀ t,run t A=run t B)
    (a : List Row) (P : a∈pruneC (cnf A)) :
    ∃ b,b∈pruneC (cnf B) ∧ CMatch a b ∧ ∀ c,c∈pruneC (cnf B) → CMatch a c → b=c :=
  MasonBooleanClauseSemantics.cBoolean_unique
    (fun t=>(c_run t A).trans ((H t).trans (c_run t B).symm)) a P

theorem distrib (t : Row→Bool) (A B C : Expr) :
    run t (.meet A (.join B C))=run t (.join (.meet A B) (.meet A C)) := by
  change (run t A && (run t B || run t C)) =
    ((run t A && run t B) || (run t A && run t C))
  cases run t A <;> cases run t B <;> cases run t C <;> rfl

#print axioms d_run
#print axioms c_run
#print axioms dUnique
#print axioms cUnique
#print axioms distrib
end CoefficientPole.MasonBooleanExpression1750
