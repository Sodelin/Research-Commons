import MasonIncidenceModelCheck1800
set_option autoImplicit false
namespace CoefficientPole.MasonTreeModelCheck
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr Clauses dnf cnf eval)
open MasonBooleanExpression1750 (run d_run)
open MasonCoefficientBooleanTree (c_run)
open MasonCoefficientBooleanBridge (AtomModel Respects coeffModel associateModel scan_respects)
open MasonIncidenceModelCheck (sameCheck sameCheck_exact drop included_exact drop_refl)
open MasonBooleanClauseSemantics (din cin anyTrue allTrue allFalse)
open MasonClausePrune (hit hit_witness)
open MasonAntichain (hit_of_member)

abbrev SameTruth (M : AtomModel) (A B : Expr) :=
  ∀ t,Respects M t → run t A=run t B

def dCheck (M : AtomModel) (A B : Expr) : Bool := sameCheck M (dnf A) (dnf B)
def cCheck (M : AtomModel) (A B : Expr) : Bool := sameCheck M (cnf A) (cnf B)

theorem dCheck_exact (M : AtomModel) (A B : Expr) :
    dCheck M A B=true ↔ SameTruth M A B := by
  constructor
  · intro H t T
    exact (d_run t A).symm.trans
      (((MasonIncidenceModelCheck.dExact M _ _).mpr ((sameCheck_exact M _ _).mp H) t T).trans (d_run t B))
  · intro H
    exact (sameCheck_exact M _ _).mpr ((MasonIncidenceModelCheck.dExact M _ _).mp
      (fun t T=>(d_run t A).trans ((H t T).trans (d_run t B).symm)))

theorem cCheck_exact (M : AtomModel) (A B : Expr) :
    cCheck M A B=true ↔ SameTruth M A B := by
  constructor
  · intro H t T
    exact (c_run t A).symm.trans
      (((MasonIncidenceModelCheck.cExact M _ _).mpr ((sameCheck_exact M _ _).mp H) t T).trans (c_run t B))
  · intro H
    exact (sameCheck_exact M _ _).mpr ((MasonIncidenceModelCheck.cExact M _ _).mp
      (fun t T=>(c_run t A).trans ((H t T).trans (c_run t B).symm)))

/-- The two finite incidence auditors agree, even when they generate
    different-sized intermediate normal forms. -/
theorem auditors (M : AtomModel) (A B : Expr) : dCheck M A B=cCheck M A B := by
  cases D : dCheck M A B with
  | true => exact ((cCheck_exact M A B).mpr ((dCheck_exact M A B).mp D)).symm
  | false =>
    cases C : cCheck M A B with
    | false => rfl
    | true => cases D.symm.trans ((dCheck_exact M A B).mpr ((cCheck_exact M A B).mp C))

/-- A failed directional cover has a concrete separator: the valuation
    true precisely on atom classes hitting one uncovered source clause. -/
theorem directional_separator (M : AtomModel) (X Y : Clauses)
    (H : MasonIncidenceModelCheck.coverCheck M X Y=false) :
    ∃ a,a∈X ∧ Respects M (fun x=>hit M.key x a) ∧
      din (fun x=>hit M.key x a) X=true ∧ din (fun x=>hit M.key x a) Y=false := by
  obtain ⟨a,I,E⟩ := (allFalse _ _).mp H
  let t (x : Row) := hit M.key x a
  have A : din t X=true := by
    unfold din
    apply (anyTrue (fun b : List Row=>List.all b t) X).mpr
    exact ⟨a,I,(allTrue t a).mpr (fun x J=>hit_of_member M.key x x a (M.refl x) J)⟩
  refine ⟨a,I,scan_respects M a,A,?_⟩
  cases B : din t Y with
  | false => rfl
  | true =>
    obtain ⟨b,J,K⟩ := (anyTrue _ _).mp B
    apply False.elim (E (hit_of_member _ _ _ _ ?_ J))
    exact (included_exact M b a).mpr (fun x L=>hit_witness M.key x a ((allTrue _ _).mp K x L))

def factored : Expr := .join (.atom [0,1]) (.atom [1,1])
def atomized : Expr := .atom [0,1,1]

theorem fixtures :
    eval factored=eval atomized ∧
    dCheck coeffModel factored atomized=false ∧ cCheck coeffModel factored atomized=false ∧
    dCheck associateModel (.atom [4,4]) (.atom [-4,-4,0])=true ∧
    dCheck coeffModel (.atom [4,4]) (.atom [-4,-4,0])=false :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms dCheck_exact
#print axioms cCheck_exact
#print axioms auditors
#print axioms directional_separator
#print axioms fixtures
end CoefficientPole.MasonTreeModelCheck
