import MasonSeparatorClassMinimum1815
import MasonGreedyMinimumBoundary1815
set_option autoImplicit false
namespace CoefficientPole.MasonFullAtomUniverse
open MasonFiniteLattice (Row)
open MasonCoefficientBooleanBridge (AtomModel Respects scan_respects)
open MasonExpressionNF (Expr)
open MasonBooleanExpression1750 (run)
open MasonSparseSeparator (compact)
open MasonComputedSeparator (witness)
open MasonClausePrune (hit_witness)
open MasonAntichain (hit_of_member)

def atoms : Expr→List Row
  | .atom p => [p]
  | .bottom => []
  | .top => []
  | .meet A B => atoms A++atoms B
  | .join A B => atoms A++atoms B

def pool (M : AtomModel) (A B : Expr) : List Row :=
  compact M (atoms A++atoms B)

def truthRows (t : Row→Bool) : List Row→List Row
  | [] => []
  | p::ps => if t p then p::truthRows t ps else truthRows t ps

theorem truthRows_mem (t : Row→Bool) (xs : List Row) (p : Row) :
    p∈truthRows t xs ↔ p∈xs ∧ t p=true := by
  induction xs with
  | nil =>
    constructor
    · intro H; cases H
    · intro ⟨H,_⟩; cases H
  | cons q qs ih =>
    cases E : t q with
    | false =>
      rw [truthRows,E]
      constructor
      · intro H
        exact ⟨.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro ⟨H,F⟩
        cases H with
        | head => cases E.symm.trans F
        | tail _ H => exact ih.mpr ⟨H,F⟩
    | true =>
      rw [truthRows,E]
      constructor
      · intro H
        cases H with
        | head => exact ⟨.head _,E⟩
        | tail _ H => exact ⟨.tail _ (ih.mp H).1,(ih.mp H).2⟩
      · intro ⟨H,F⟩
        cases H with
        | head => exact .head _
        | tail _ H => exact .tail _ (ih.mpr ⟨H,F⟩)

theorem truthRows_sublist (t : Row→Bool) (xs : List Row) : (truthRows t xs).Sublist xs := by
  induction xs with
  | nil => exact .slnil
  | cons p ps ih =>
    cases E : t p with
    | false => rw [truthRows,E]; exact .cons p ih
    | true => rw [truthRows,E]; exact .cons₂ p ih

def projected (M : AtomModel) (t : Row→Bool) (A B : Expr) : List Row :=
  truthRows t (pool M A B)

private theorem eq_true {a b : Bool} (H : a=true ↔ b=true) : a=b := by
  cases a <;> cases b
  · rfl
  · exact H.mpr rfl
  · exact (H.mp rfl).symm
  · rfl

private theorem witness_projected (M : AtomModel) (t : Row→Bool) (T : Respects M t)
    (X : List Row) (p : Row) (P : p∈X) :
    MasonComputedSeparator.witness M (truthRows t (compact M X)) p=t p := by
  apply eq_true
  constructor
  · intro E
    obtain ⟨q,J,K⟩ := hit_witness M.key p _ E
    exact (T K).trans ((truthRows_mem t _ _).mp J).2
  · intro E
    have H := hit_of_member M.key p p X (M.refl p) P
    obtain ⟨q,J,K,_⟩ := (MasonSparseSeparator.true_unique M X p).mp H
    have I := (truthRows_mem t _ _).mpr ⟨J,(T K).symm.trans E⟩
    exact hit_of_member M.key p q _ K I

/-- Pointwise agreement is required only for actual leaf occurrences.
    It does not claim to reconstruct truth for unmentioned atom classes. -/
theorem run_on_atoms {s t : Row→Bool} (A : Expr) (H : ∀ p,p∈atoms A → s p=t p) :
    run s A=run t A := by
  induction A with
  | atom p => exact H p (.head _)
  | bottom => rfl
  | top => rfl
  | meet A B i j =>
    change (run s A && run s B)=(run t A && run t B)
    rw [i (fun p P=>H p (List.mem_append.mpr (.inl P))),
      j (fun p P=>H p (List.mem_append.mpr (.inr P)))]
  | join A B i j =>
    change (run s A || run s B)=(run t A || run t B)
    rw [i (fun p P=>H p (List.mem_append.mpr (.inl P))),
      j (fun p P=>H p (List.mem_append.mpr (.inr P)))]

theorem project_on_atoms (M : AtomModel) (t : Row→Bool) (T : Respects M t)
    (A B : Expr) (p : Row) (I : p∈atoms A ∨ p∈atoms B) :
    MasonComputedSeparator.witness M (projected M t A B) p=t p :=
  witness_projected M t T (atoms A++atoms B) p (List.mem_append.mpr I)

theorem project_exact (M : AtomModel) (t : Row→Bool) (T : Respects M t) (A B : Expr) :
    run (MasonComputedSeparator.witness M (projected M t A B)) A=run t A ∧
    run (MasonComputedSeparator.witness M (projected M t A B)) B=run t B :=
  ⟨run_on_atoms A (fun p I=>project_on_atoms M t T A B p (.inl I)),
    run_on_atoms B (fun p I=>project_on_atoms M t T A B p (.inr I))⟩

/-- Finite-subset completeness: every respected valuation is represented
    on this pair of trees by the true classes of the compact leaf pool. -/
theorem finite_exact (M : AtomModel) (A B : Expr) :
    MasonTreeModelCheck.SameTruth M A B ↔
      ∀ rows,rows.Sublist (pool M A B) →
        run (MasonComputedSeparator.witness M rows) A=run (MasonComputedSeparator.witness M rows) B := by
  constructor
  · intro H rows _
    exact H _ (scan_respects M rows)
  · intro H t T
    have U := project_exact M t T A B
    exact U.1.symm.trans ((H _ (truthRows_sublist t _)).trans U.2)

#print axioms truthRows_mem
#print axioms truthRows_sublist
#print axioms project_on_atoms
#print axioms project_exact
#print axioms finite_exact
end CoefficientPole.MasonFullAtomUniverse
