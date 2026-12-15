import MasonAbsorptionGap1835
import MasonTotalAbsorption1655
set_option autoImplicit false
namespace CoefficientPole.MasonEarlyAbsorption
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr dnf eval)
open MasonIncidenceModelCheck (prune)
open MasonCoefficientBooleanBridge (AtomModel)
open MasonAbsorptionGap (absorb select_one)
open MasonBooleanExpression1750 (run)
open MasonFullAtomUniverse (pool)
open MasonSeparatorClassMinimum (project)
open MasonGlobalSeparator (differs)
open MasonReducedDnfMinimum (rows)
open ListDegree (coefficients)

theorem truth (t : Row → Bool) (p : Row) (U : Expr) :
    run t (absorb p U)=run t (.atom p) := by
  change ((t p && run t U) || t p)=t p
  cases t p <;> cases run t U <;> rfl

theorem coefficient (p : Row) (U : Expr) (k : Nat) :
    coefficients (eval (absorb p U)) k=coefficients (eval (.atom p)) k := by
  let a := eval (.atom p)
  let b := eval U
  let A := MasonIntegralGcdTotal.associate a
  exact (MasonTotalAbsorption.lcm_absorbs_gcd a b k).trans
    (MasonTotalLcmAlgebra.equivalent (MasonTotalAbsorption.associate_normalized a)
      (MasonTotalAbsorption.associate_normalized p)
      A.backward A.forward k)

-- The original pool remains available, but U's DNF is never generated.
def earlyRows (M : AtomModel) (p : Row) (U B : Expr) : List (List Row) :=
  ([[p]] ++ prune M (dnf B)).map (fun a=>project M a (pool M (absorb p U) B))

theorem rows_exact (M : AtomModel) (p : Row) (U B : Expr) :
    earlyRows M p U B = rows M (absorb p U) B := by
  have E : dnf (absorb p U)=(dnf U).map (fun a=>p::a) ++ [[p]] := by
    change (((dnf U).map (fun a=>p::a)) ++ []) ++ [[p]] = _
    rw [List.append_nil]
  rw [earlyRows,rows,E,select_one]

private theorem scan_congr (f g : List Row→Bool) (H : ∀ x,f x=g x)
    (C : List (List Row)) :
    MasonClauseScanBudget.scan f C=MasonClauseScanBudget.scan g C := by
  induction C with
  | nil => rfl
  | cons p ps ih => rw [MasonClauseScanBudget.scan,MasonClauseScanBudget.scan,ih,H]

theorem scan_exact (M : AtomModel) (p : Row) (U B : Expr) :
    MasonClauseScanBudget.scan (differs M (.atom p) B) (earlyRows M p U B) =
    MasonClauseScanBudget.scan (differs M (absorb p U) B) (rows M (absorb p U) B) := by
  rw [rows_exact]
  apply scan_congr
  intro C
  unfold differs
  rw [truth]
  
theorem generated (M : AtomModel) (p : Row) (U B : Expr) :
    (earlyRows M p U B).length=1+(prune M (dnf B)).length := by
  rw [earlyRows,List.length_map,List.length_append]
  rfl

def verdictRows {M : AtomModel} {A B : Expr} :
    MasonDnfMinimum.Verdict M A B → Option (List Row)
  | .same _ => none
  | .best w => some w.rows

theorem certified (M : AtomModel) (p : Row) (U B : Expr) :
    (MasonClauseScanBudget.scan (differs M (.atom p) B) (earlyRows M p U B)).best =
    verdictRows (MasonReducedDnfMinimum.audit M (absorb p U) B) := by
  rw [scan_exact,MasonClauseScanBudget.exact_replay,MasonReducedDnfMinimum.audit]
  split <;> rename_i E <;> rw [E] <;> rfl

#print axioms truth
#print axioms coefficient
#print axioms scan_exact
#print axioms generated
#print axioms certified
end CoefficientPole.MasonEarlyAbsorption
