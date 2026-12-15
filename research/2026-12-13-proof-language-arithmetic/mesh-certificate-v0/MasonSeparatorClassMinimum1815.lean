import MasonFiniteSeparatorMinimum1815
set_option autoImplicit false
namespace CoefficientPole.MasonSeparatorClassMinimum
open MasonFiniteLattice (Row)
open MasonCoefficientBooleanBridge (AtomModel)
open MasonClausePrune (hit hit_witness)
open MasonAntichain (hit_of_member)
open MasonExpressionNF (Expr)
open MasonSeparatorVerifier (check)
open MasonFiniteSeparatorMinimum (Minimum accept)
open MasonSparseSeparator (run_recode)

abbrev IncludedSupport (M : AtomModel) (wanted pool : List Row) :=
  ∀ x,x∈wanted → ∃ y,y∈pool ∧ M.key x y=true

def project (M : AtomModel) (wanted : List Row) : List Row→List Row
  | [] => []
  | p::ps => if hit M.key p wanted then p::project M wanted ps else project M wanted ps

theorem project_exact (M : AtomModel) (wanted pool : List Row) (p : Row) :
    p∈project M wanted pool ↔ p∈pool ∧ hit M.key p wanted=true := by
  induction pool with
  | nil =>
    constructor
    · intro H; cases H
    · intro ⟨H,_⟩; cases H
  | cons q qs ih =>
    cases E : hit M.key q wanted with
    | true =>
      rw [project,E]
      constructor
      · intro H
        cases H with
        | head => exact ⟨.head _,E⟩
        | tail _ H => exact ⟨.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro ⟨H,J⟩
        cases H with
        | head => exact .head _
        | tail _ H => exact .tail _ (ih.mpr ⟨H,J⟩)
    | false =>
      rw [project,E]
      constructor
      · intro H
        exact ⟨.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro ⟨H,J⟩
        cases H with
        | head => cases E.symm.trans J
        | tail _ H => exact ih.mpr ⟨H,J⟩

theorem sublist (M : AtomModel) (wanted pool : List Row) : (project M wanted pool).Sublist pool := by
  induction pool with
  | nil => exact .slnil
  | cons p ps ih =>
    cases E : hit M.key p wanted with
    | true => rw [project,E]; exact .cons₂ p ih
    | false => rw [project,E]; exact .cons p ih

private theorem bool_eq {a b : Bool} (H : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact H.mpr rfl
  · exact (H.mp rfl).symm
  · rfl

/-- Any assignment whose true classes are present in the finite pool
    can be re-expressed literally as a pool sublist, even if its payload
    uses different aliases or order. -/
theorem valuation_exact (M : AtomModel) (wanted pool : List Row)
    (H : IncludedSupport M wanted pool) (p : Row) :
    MasonComputedSeparator.witness M (project M wanted pool) p=MasonComputedSeparator.witness M wanted p := by
  apply bool_eq
  constructor
  · intro V
    obtain ⟨a,I,E⟩ := hit_witness M.key p (project M wanted pool) V
    obtain ⟨b,J,F⟩ := hit_witness M.key a wanted ((project_exact M wanted pool a).mp I).2
    exact hit_of_member _ _ _ _ (M.transitive E F) J
  · intro V
    obtain ⟨a,I,E⟩ := hit_witness M.key p wanted V
    obtain ⟨b,J,F⟩ := H a I
    have u := hit_of_member M.key b a wanted (M.symm F) I
    exact hit_of_member M.key p b (project M wanted pool) (M.transitive E F)
      ((project_exact M wanted pool b).mpr ⟨J,u⟩)

theorem check_exact (M : AtomModel) (A B : Expr) (d : Bool) (wanted pool : List Row)
    (H : IncludedSupport M wanted pool) :
    check M A B (d,project M wanted pool)=check M A B (d,wanted) := by
  have U := run_recode (valuation_exact M wanted pool H) A
  have V := run_recode (valuation_exact M wanted pool H) B
  unfold check
  change (if d then MasonBooleanExpression1750.run (MasonComputedSeparator.witness M (project M wanted pool)) A &&
      !(MasonBooleanExpression1750.run (MasonComputedSeparator.witness M (project M wanted pool)) B) else
      !(MasonBooleanExpression1750.run (MasonComputedSeparator.witness M (project M wanted pool)) A) &&
      MasonBooleanExpression1750.run (MasonComputedSeparator.witness M (project M wanted pool)) B)=_
  rw [U,V]

/-- Cost compared to arbitrary alias/order spellings of valuations inside
    the given pool. On a compact pool, projected size counts the occupied
    source alias classes; it is not a claim about another atom universe. -/
theorem minimum_classes {M : AtomModel} {A B : Expr} {d : Bool} {pool : List Row} (S : Minimum M A B d pool)
    (candidate : List Row) (I : IncludedSupport M candidate pool)
    (V : check M A B (d,candidate)=true) :
    S.rows.length≤(project M candidate pool).length :=
  S.minimal _ (sublist M candidate pool) ((check_exact M A B d candidate pool I).trans V)

#print axioms project_exact
#print axioms sublist
#print axioms valuation_exact
#print axioms check_exact
#print axioms minimum_classes
end CoefficientPole.MasonSeparatorClassMinimum
