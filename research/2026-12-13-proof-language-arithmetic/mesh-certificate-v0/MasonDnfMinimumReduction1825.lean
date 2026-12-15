import MasonGlobalSeparator1820
set_option autoImplicit false
namespace CoefficientPole.MasonDnfMinimumReduction
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr dnf Clauses)
open MasonBooleanExpression1750 (run d_run)
open MasonExpressionSubstitution (merge_mem)
open MasonBooleanClauseSemantics (din anyTrue allTrue)
open MasonCoefficientBooleanBridge (AtomModel Respects)
open MasonFullAtomUniverse (atoms pool truthRows projected)
open MasonSeparatorClassMinimum (project IncludedSupport)
open MasonComputedSeparator (witness)
open MasonClausePrune (hit hit_witness mapped_mem)
open MasonAntichain (hit_of_member)
open MasonSparseSeparator (compact true_unique run_recode)

theorem clause_atoms (A : Expr) (a : List Row) (I : a∈dnf A) :
    ∀ p,p∈a → p∈atoms A := by
  induction A generalizing a with
  | atom p =>
    cases I with
    | head => exact fun _ H=>H
    | tail _ H => cases H
  | bottom => cases I
  | top =>
    cases I with
    | head => intro _ H; cases H
    | tail _ H => cases H
  | meet A B L R =>
    obtain ⟨l,I,r,J,E⟩ := (merge_mem (dnf A) (dnf B) a).mp I
    intro p H
    rw [E] at H
    cases List.mem_append.mp H with
    | inl H => exact List.mem_append.mpr (.inl (L l I p H))
    | inr H => exact List.mem_append.mpr (.inr (R r J p H))
  | join A B L R =>
    intro p H
    cases List.mem_append.mp I with
    | inl I => exact List.mem_append.mpr (.inl (L a I p H))
    | inr I => exact List.mem_append.mpr (.inr (R a I p H))

theorem truth_mono {s t : Row→Bool} (H : ∀ p,s p=true → t p=true) (A : Expr)
    (E : run s A=true) : run t A=true := by
  obtain ⟨a,I,K⟩ := (anyTrue _ _).mp ((d_run s A).trans E)
  have J : din t (dnf A)=true :=
    (anyTrue (fun xs : List Row=>xs.all t) (dnf A)).mpr ⟨a,I,
      (allTrue _ _).mpr (fun p P=>H p ((allTrue _ _).mp K p P))⟩
  exact (d_run t A).symm.trans J

theorem clause_true (M : AtomModel) (A : Expr) (a : List Row) (I : a∈dnf A) :
    run (MasonComputedSeparator.witness M a) A=true := by
  let t := MasonComputedSeparator.witness M a
  have H : din t (dnf A)=true :=
    (anyTrue (fun xs : List Row=>xs.all t) (dnf A)).mpr ⟨a,I,
      (allTrue _ _).mpr (fun p P=>hit_of_member M.key p p a (M.refl p) P)⟩
  exact (d_run t A).symm.trans H

theorem project_true_sublist (M : AtomModel) (t : Row→Bool) (a X : List Row)
    (H : ∀ p,hit M.key p a=true → t p=true) :
    (project M a X).Sublist (truthRows t X) := by
  induction X with
  | nil => exact .slnil
  | cons p ps ih =>
    cases E : hit M.key p a with
    | true => rw [project,E,truthRows,H p E]; exact .cons₂ p ih
    | false =>
      rw [project,E]
      cases F : t p with
      | false => rw [truthRows,F]; exact ih
      | true => rw [truthRows,F]; exact .cons p ih

theorem clause_in_pool (M : AtomModel) (S : Expr) (a X : List Row)
    (I : a∈dnf S) (H : ∀ p,p∈atoms S → p∈X) : IncludedSupport M a (compact M X) := by
  intro p P
  have J := H p (clause_atoms S a I p P)
  obtain ⟨q,Q,E,_⟩ := (true_unique M X p).mp (hit_of_member M.key p p X (M.refl p) J)
  exact ⟨q,Q,E⟩

/-- Any directional separator supplies a satisfied source DNF clause
    whose projected support is a sublist of the separator's true rows.
    Its own valuation witnesses the same direction, with no added class. -/
theorem an_uncovered (M : AtomModel) {S T : Expr} (t : Row→Bool) (R : Respects M t)
    (P : run t S=true) (Q : run t T=false) (X : List Row)
    (F : ∀ p,p∈atoms S → p∈X) :
    ∃ a,a∈dnf S ∧
      run (MasonComputedSeparator.witness M (project M a (compact M X))) S=true ∧
      run (MasonComputedSeparator.witness M (project M a (compact M X))) T=false ∧
      (project M a (compact M X)).Sublist (truthRows t (compact M X)) := by
  obtain ⟨a,I,H⟩ := (anyTrue _ _).mp ((d_run t S).trans P)
  have less : ∀ p,hit M.key p a=true → t p=true := by
    intro p J
    obtain ⟨q,V,E⟩ := hit_witness M.key p a J
    exact (R E).trans ((allTrue _ _).mp H q V)
  let V := MasonSeparatorClassMinimum.valuation_exact M a (compact M X) (clause_in_pool M S a X I F)
  have other : run (MasonComputedSeparator.witness M a) T=false := by
    cases E : run (MasonComputedSeparator.witness M a) T with
    | false => rfl
    | true => cases (truth_mono less T E).symm.trans Q
  refine ⟨a,I,(run_recode V S).trans (clause_true M S a I),
    (run_recode V T).trans other,project_true_sublist M t a _ less⟩

/-- No secondary powerset list: one source-ordered candidate per generated
    DNF clause, projected to the complete compact leaf pool. -/
def candidates (M : AtomModel) (A B : Expr) : List (List Row) :=
  (dnf A++dnf B).map (fun a=>project M a (pool M A B))

theorem candidate_count (M : AtomModel) (A B : Expr) :
    (candidates M A B).length=(dnf A).length+(dnf B).length := by
  rw [candidates,List.length_map,List.length_append]

theorem candidate_sublist (M : AtomModel) (A B : Expr)
    (xs : List Row) (I : xs∈candidates M A B) : xs.Sublist (pool M A B) := by
  obtain ⟨a,_,E⟩ := (mapped_mem _ _ _).mp I
  rw [E]
  exact MasonSeparatorClassMinimum.sublist _ _ _

theorem completeness (M : AtomModel) (A B : Expr) (t : Row→Bool) (R : Respects M t)
    (H : run t A≠run t B) : ∃ xs,xs∈candidates M A B ∧
      MasonGlobalSeparator.differs M A B xs=true ∧ xs.Sublist (projected M t A B) := by
  cases P : run t A <;> cases Q : run t B
  · exact False.elim (H (P.trans Q.symm))
  · obtain ⟨a,I,L,S,U⟩ := an_uncovered M t R Q P (atoms A++atoms B)
      (fun _ E=>List.mem_append.mpr (.inr E))
    exact ⟨_,(mapped_mem _ _ _).mpr ⟨a,List.mem_append.mpr (.inr I),rfl⟩,
      (MasonGlobalSeparator.differs_exact _ _ _ _).mpr (fun E=>Bool.noConfusion (S.symm.trans (E.trans L))),U⟩
  · obtain ⟨a,I,L,S,U⟩ := an_uncovered M t R P Q (atoms A++atoms B)
      (fun _ E=>List.mem_append.mpr (.inl E))
    exact ⟨_,(mapped_mem _ _ _).mpr ⟨a,List.mem_append.mpr (.inl I),rfl⟩,
      (MasonGlobalSeparator.differs_exact _ _ _ _).mpr (fun E=>Bool.noConfusion (L.symm.trans (E.trans S))),U⟩
  · exact False.elim (H (P.trans Q.symm))

#print axioms clause_atoms
#print axioms project_true_sublist
#print axioms an_uncovered
#print axioms candidate_count
#print axioms completeness
end CoefficientPole.MasonDnfMinimumReduction
