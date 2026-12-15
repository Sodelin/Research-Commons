import MasonClauseScanBudget1825
set_option autoImplicit false
namespace CoefficientPole.MasonReducedDnfMinimum
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr dnf)
open MasonBooleanExpression1750 (run d_run)
open MasonBooleanClauseSemantics (din anyTrue allTrue)
open MasonCoefficientBooleanBridge (AtomModel Respects)
open MasonIncidenceModelCheck (prune drop selected_covers din_transport)
open MasonFullAtomUniverse (atoms pool projected truthRows)
open MasonDnfMinimumReduction (clause_atoms clause_true truth_mono project_true_sublist clause_in_pool)
open MasonSeparatorClassMinimum (project)
open MasonSparseSeparator (compact run_recode)
open MasonClausePrune (hit hit_witness mapped_mem)
open MasonFiniteSeparatorMinimum (search)

def rows (M : AtomModel) (A B : Expr) : List (List Row) :=
  (prune M (dnf A)++prune M (dnf B)).map (fun a=>project M a (pool M A B))

theorem count (M : AtomModel) (A B : Expr) :
    (rows M A B).length=(prune M (dnf A)).length+(prune M (dnf B)).length := by
  rw [rows,List.length_map,List.length_append]

theorem probes (M : AtomModel) (A B : Expr) :
    (MasonClauseScanBudget.scan (MasonGlobalSeparator.differs M A B) (rows M A B)).probes =
      (prune M (dnf A)).length+(prune M (dnf B)).length :=
  (MasonClauseScanBudget.probes_exact _ _).trans (count M A B)

theorem no_more_probes (M : AtomModel) (A B : Expr) :
    (rows M A B).length≤(dnf A).length+(dnf B).length := by
  rw [count]
  exact Nat.add_le_add (MasonSparseSeparator.select_length _ _) (MasonSparseSeparator.select_length _ _)

theorem old_member (M : AtomModel) (A B : Expr) (r : List Row) (I : r∈rows M A B) :
    r∈MasonDnfMinimumReduction.candidates M A B := by
  obtain ⟨a,J,E⟩ := (mapped_mem _ _ _).mp I
  apply (mapped_mem _ _ _).mpr
  refine ⟨a,?_,E⟩
  cases List.mem_append.mp J with
  | inl H => exact List.mem_append.mpr (.inl (MasonAntichain.subset (drop M) (dnf A) a H))
  | inr H => exact List.mem_append.mpr (.inr (MasonAntichain.subset (drop M) (dnf B) a H))

theorem retained_uncovered (M : AtomModel) {S T : Expr} (t : Row→Bool) (R : Respects M t)
    (P : run t S=true) (Q : run t T=false) (X : List Row) (F : ∀ p,p∈atoms S → p∈X) :
    ∃ a,a∈prune M (dnf S) ∧
      run (MasonComputedSeparator.witness M (project M a (compact M X))) S=true ∧
      run (MasonComputedSeparator.witness M (project M a (compact M X))) T=false ∧
      (project M a (compact M X)).Sublist (truthRows t (compact M X)) := by
  have yes := din_transport M (selected_covers M (dnf S)) R ((d_run t S).trans P)
  obtain ⟨a,I,H⟩ := (anyTrue _ _).mp yes
  have J := MasonAntichain.subset (drop M) (dnf S) a I
  have less : ∀ p,hit M.key p a=true → t p=true := by
    intro p E
    obtain ⟨q,V,K⟩ := hit_witness M.key p a E
    exact (R K).trans ((allTrue _ _).mp H q V)
  let V := MasonSeparatorClassMinimum.valuation_exact M a (compact M X)
    (clause_in_pool M S a X J F)
  have other : run (MasonComputedSeparator.witness M a) T=false := by
    cases E : run (MasonComputedSeparator.witness M a) T with
    | false => rfl
    | true => cases (truth_mono less T E).symm.trans Q
  exact ⟨a,I,(run_recode V S).trans (clause_true M S a J),
    (run_recode V T).trans other,project_true_sublist M t a _ less⟩

theorem completeness (M : AtomModel) (A B : Expr) (t : Row→Bool) (R : Respects M t)
    (H : run t A≠run t B) : ∃ xs,xs∈rows M A B ∧
      MasonGlobalSeparator.differs M A B xs=true ∧ xs.Sublist (projected M t A B) := by
  cases P : run t A <;> cases Q : run t B
  · exact False.elim (H (P.trans Q.symm))
  · obtain ⟨a,I,L,S,U⟩ := retained_uncovered M t R Q P (atoms A++atoms B)
      (fun _ E=>List.mem_append.mpr (.inr E))
    exact ⟨_,(mapped_mem _ _ _).mpr ⟨a,List.mem_append.mpr (.inr I),rfl⟩,
      (MasonGlobalSeparator.differs_exact _ _ _ _).mpr (fun E=>Bool.noConfusion (S.symm.trans (E.trans L))),U⟩
  · obtain ⟨a,I,L,S,U⟩ := retained_uncovered M t R P Q (atoms A++atoms B)
      (fun _ E=>List.mem_append.mpr (.inl E))
    exact ⟨_,(mapped_mem _ _ _).mpr ⟨a,List.mem_append.mpr (.inl I),rfl⟩,
      (MasonGlobalSeparator.differs_exact _ _ _ _).mpr (fun E=>Bool.noConfusion (L.symm.trans (E.trans S))),U⟩
  · exact False.elim (H (P.trans Q.symm))

/-- Same certified global result, now searching only antichain clauses. -/
def audit (M : AtomModel) (A B : Expr) : MasonDnfMinimum.Verdict M A B :=
  match search (MasonGlobalSeparator.differs M A B) (rows M A B) with
  | .none N => .same (fun t T=>by
      cases E : decide (run t A=run t B) with
      | true => exact of_decide_eq_true E
      | false =>
        obtain ⟨xs,I,Q,_⟩ := completeness M A B t T (of_decide_eq_false E)
        cases (N xs I).symm.trans Q)
  | .best p I H J => .best ⟨p,old_member _ _ _ _ I,H,fun t T E=>by
      obtain ⟨q,Q,h,L⟩ := completeness M A B t T E
      exact Nat.le_trans (J q Q h) (List.Sublist.length_le L)⟩

theorem equal_cost {M : AtomModel} {A B : Expr} (P Q : MasonDnfMinimum.Minimum M A B) :
    P.rows.length=Q.rows.length := by
  apply Nat.le_antisymm
  · exact Nat.le_trans
      (P.least _ (MasonCoefficientBooleanBridge.scan_respects M Q.rows)
        ((MasonGlobalSeparator.differs_exact M A B _).mp Q.separates))
      (Nat.le_of_eq Q.cost)
  · exact Nat.le_trans
      (Q.least _ (MasonCoefficientBooleanBridge.scan_respects M P.rows)
        ((MasonGlobalSeparator.differs_exact M A B _).mp P.separates))
      (Nat.le_of_eq P.cost)

#print axioms probes
#print axioms no_more_probes
#print axioms retained_uncovered
#print axioms audit
#print axioms equal_cost
end CoefficientPole.MasonReducedDnfMinimum
