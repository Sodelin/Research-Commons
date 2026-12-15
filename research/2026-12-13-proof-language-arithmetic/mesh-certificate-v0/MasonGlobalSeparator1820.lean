import MasonFullAtomUniverse1820
set_option autoImplicit false
namespace CoefficientPole.MasonGlobalSeparator
open MasonFiniteLattice (Row)
open MasonCoefficientBooleanBridge (AtomModel Respects coeffModel)
open MasonExpressionNF (Expr)
open MasonBooleanExpression1750 (run)
open MasonSeparatorVerifier (Payload check)
open MasonFullAtomUniverse (pool projected project_exact truthRows_sublist)
open MasonFiniteSeparatorMinimum (search sublists sublists_exact)
open MasonTreeModelCheck (SameTruth)

/-- Accept either separation direction, so minimum cardinality is compared
    between left-only and right-only models as well. -/
def differs (M : AtomModel) (A B : Expr) (xs : List Row) : Bool :=
  let a := run (MasonComputedSeparator.witness M xs) A
  let b := run (MasonComputedSeparator.witness M xs) B
  if a then !b else b

private theorem bit_exact (a b : Bool) :
    (if a then !b else b)=true ↔ a≠b := by
  cases a <;> cases b
  · constructor
    · intro H; cases H
    · intro H; exact False.elim (H rfl)
  · constructor
    · intro _ H; cases H
    · intro _; rfl
  · constructor
    · intro _ H; cases H
    · intro _; rfl
  · constructor
    · intro H; cases H
    · intro H; exact False.elim (H rfl)

private theorem bit_false (a b : Bool) (H : (if a then !b else b)=false) : a=b := by
  cases a <;> cases b
  · rfl
  · cases H
  · cases H
  · rfl

theorem differs_exact (M : AtomModel) (A B : Expr) (xs : List Row) :
    differs M A B xs=true ↔
      run (MasonComputedSeparator.witness M xs) A ≠ run (MasonComputedSeparator.witness M xs) B :=
  bit_exact _ _

structure Minimum (M : AtomModel) (A B : Expr) where
  rows : List Row
  fromUniverse : rows.Sublist (pool M A B)
  separates : differs M A B rows=true
  minimal : ∀ q,q.Sublist (pool M A B) → differs M A B q=true → rows.length≤q.length

/-- Global cost for these two expressions: count true classes in the
    complete compact leaf pool, never classes outside either tree. -/
theorem min_all_valuations {M : AtomModel} {A B : Expr} (S : Minimum M A B)
    (t : Row→Bool) (T : Respects M t) (H : run t A≠run t B) :
    S.rows.length≤(projected M t A B).length := by
  have U := project_exact M t T A B
  exact S.minimal _ (truthRows_sublist t _)
    ((differs_exact M A B _).mpr (fun E=>H (U.1.symm.trans (E.trans U.2))))

inductive Verdict (M : AtomModel) (A B : Expr) where
  | same : SameTruth M A B → Verdict M A B
  | best : Minimum M A B → Verdict M A B

/-- Total exhaustive proof-carrying auditor on precisely both trees'
    compact atom classes. No supplied witness or feasibility assumption. -/
def audit (M : AtomModel) (A B : Expr) : Verdict M A B :=
  match search (differs M A B) (sublists (pool M A B)) with
  | .none N =>
    .same ((MasonFullAtomUniverse.finite_exact M A B).mpr
        (fun xs S=>bit_false _ _ (N xs ((sublists_exact _ _).mpr S))))
  | .best q J H K =>
    .best ⟨q,(sublists_exact _ _).mp J,H,fun xs S E=>K xs ((sublists_exact _ _).mpr S) E⟩

def Verdict.payload {M : AtomModel} {A B : Expr} : Verdict M A B→Option Payload
  | .same _ => none
  | .best R => some (run (MasonComputedSeparator.witness M R.rows) A,R.rows)

private theorem check_bit (x y : Bool) (H : x≠y) :
    (if x then x && !y else !x && y)=true := by
  cases x <;> cases y
  · exact False.elim (H rfl)
  · rfl
  · rfl
  · exact False.elim (H rfl)

theorem check_best {M : AtomModel} {A B : Expr} (S : Minimum M A B) :
    check M A B (run (MasonComputedSeparator.witness M S.rows) A,S.rows)=true :=
  check_bit _ _ ((differs_exact M A B S.rows).mp S.separates)

theorem payload_valid {M : AtomModel} {A B : Expr} (V : Verdict M A B) {p : Payload}
    (H : V.payload=some p) : check M A B p=true := by
  cases V with
  | same _ => cases H
  | best S =>
    have I := Option.some.inj H
    exact I ▸ check_best S

theorem none_exact {M : AtomModel} {A B : Expr} (V : Verdict M A B) :
    V.payload=none ↔ SameTruth M A B := by
  cases V with
  | same H => exact ⟨fun _=>H,fun _=>rfl⟩
  | best S =>
    constructor
    · intro H; cases H
    · intro H
      exact False.elim (((differs_exact M A B S.rows).mp S.separates)
        (H _ (MasonCoefficientBooleanBridge.scan_respects M S.rows)))

theorem fixtures :
    (audit coeffModel (.join (.meet (.atom [2]) (.atom [3])) (.atom [5])) .bottom).payload=some (true,[[5]]) ∧
    (audit coeffModel (.atom [5]) .top).payload=some (false,[]) ∧
    (audit coeffModel (.meet (.atom [5]) .top) (.atom [5])).payload=none :=
  ⟨rfl,rfl,rfl⟩

#print axioms differs_exact
#print axioms min_all_valuations
#print axioms audit
#print axioms payload_valid
#print axioms none_exact
#print axioms fixtures
end CoefficientPole.MasonGlobalSeparator
