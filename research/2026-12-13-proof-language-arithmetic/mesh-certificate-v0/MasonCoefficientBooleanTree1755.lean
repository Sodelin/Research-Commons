import MasonCoefficientBooleanBridge1755
set_option autoImplicit false
namespace CoefficientPole.MasonCoefficientBooleanTree
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr Clauses cnf dnf merge)
open MasonExpressionSubstitution (merge_mem)
open MasonClauseAntichain (pruneC pruneD)
open MasonClauseClasses (DMatch CMatch)
open MasonBooleanExpression1750 (run d_run)
open MasonBooleanClauseSemantics (cin din anyTrue allFalse)
open MasonCoefficientBooleanBridge (AtomModel Respects)

private theorem false_eq {a b : Bool} (H : a=false ↔ b=false) : a=b := by
  cases a <;> cases b
  · rfl
  · exact (H.mp rfl).symm
  · exact H.mpr rfl
  · rfl

private theorem or_true {a b : Bool} : (a||b)=true ↔ a=true ∨ b=true := by
  cases a with
  | false =>
    exact ⟨fun H=>.inr H,fun H=>H.elim (fun E=>by cases E) (fun E=>E)⟩
  | true =>
    exact ⟨fun _=>.inl rfl,fun _=>rfl⟩

private theorem or_false {a b : Bool} : (a||b)=false ↔ a=false ∧ b=false := by
  cases a with
  | false =>
    exact ⟨fun H=>⟨rfl,H⟩,fun H=>H.2⟩
  | true =>
    constructor
    · intro H; cases H
    · intro H; cases H.1

private theorem anyAppend {a : Type} (f : a→Bool) (xs ys : List a) :
    (xs++ys).any f=(xs.any f||ys.any f) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change (f p || (ps++ys).any f) = ((f p || ps.any f) || ys.any f)
    rw [ih]
    cases f p <;> rfl

private theorem allAppend {a : Type} (f : a→Bool) (xs ys : List a) :
    (xs++ys).all f=(xs.all f&&ys.all f) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change (f p && (ps++ys).all f) = ((f p && ps.all f) && ys.all f)
    rw [ih]
    cases f p <;> rfl

theorem c_merge (t : Row→Bool) (A B : Clauses) :
    cin t (merge A B) = (cin t A || cin t B) := by
  apply false_eq
  constructor
  · intro H
    obtain ⟨v,V,E⟩ := (allFalse _ _).mp H
    obtain ⟨a,I,b,J,F⟩ := (merge_mem A B v).mp V
    rw [F,anyAppend] at E
    exact or_false.mpr
      ⟨(allFalse _ _).mpr ⟨a,I,fun h=>E (or_true.mpr (.inl h))⟩,
       (allFalse _ _).mpr ⟨b,J,fun h=>E (or_true.mpr (.inr h))⟩⟩
  · intro H
    have U := or_false.mp H
    obtain ⟨a,I,E⟩ := (allFalse _ _).mp U.1
    obtain ⟨b,J,F⟩ := (allFalse _ _).mp U.2
    apply (allFalse _ _).mpr
    refine ⟨a++b,(merge_mem A B _).mpr ⟨a,I,b,J,rfl⟩,?_⟩
    rw [anyAppend]
    exact fun h=>(or_true.mp h).elim E F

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
    rw [allAppend,i,j]
  | join A B i j =>
    change cin t (merge (cnf A) (cnf B))=(run t A || run t B)
    rw [c_merge,i,j]

/-- Boolean semantic equality is required only for valuations respecting
    the chosen safe atom equivalence, not all raw coefficient encodings. -/
theorem dUnique (M : AtomModel) {A B : Expr} (H : ∀ t,Respects M t → run t A=run t B)
    (a : List Row) (P : a∈pruneD (dnf A)) :
    ∃ b,b∈pruneD (dnf B) ∧ DMatch a b ∧ ∀ c,c∈pruneD (dnf B) → DMatch a c → b=c :=
  MasonCoefficientBooleanBridge.dUnique M
    (fun t T=>(d_run t A).trans ((H t T).trans (d_run t B).symm)) a P

theorem cUnique (M : AtomModel) {A B : Expr} (H : ∀ t,Respects M t → run t A=run t B)
    (a : List Row) (P : a∈pruneC (cnf A)) :
    ∃ b,b∈pruneC (cnf B) ∧ CMatch a b ∧ ∀ c,c∈pruneC (cnf B) → CMatch a c → b=c :=
  MasonCoefficientBooleanBridge.cUnique M
    (fun t T=>(c_run t A).trans ((H t T).trans (c_run t B).symm)) a P

#print axioms c_merge
#print axioms c_run
#print axioms dUnique
#print axioms cUnique
end CoefficientPole.MasonCoefficientBooleanTree
