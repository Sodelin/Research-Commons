import MasonReducedDnfMinimum1830
import MasonExpressionNFFixture1725
set_option autoImplicit false
namespace CoefficientPole.MasonAbsorptionGap
open MasonFiniteLattice (Row)
open MasonExpressionNF (Expr dnf Clauses)
open MasonExpressionNFFixture (dnfWidth dnf_width)
open MasonIncidenceModelCheck (prune drop included_exact)
open MasonCoefficientBooleanBridge (AtomModel)
open MasonReducedDnfMinimum (rows probes audit)
open MasonClauseScanBudget (scan candidate_probes)
open MasonGlobalSeparator (differs)
open MasonDnfMinimumReduction (candidates)

def absorb (p : Row) (U : Expr) : Expr := .join (.meet (.atom p) U) (.atom p)

theorem select_one (M : AtomModel) (p : Row) (X : Clauses) :
    prune M (X.map (fun a=>p::a) ++ [[p]])=[[p]] := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    have d : drop M (p::a) [p]=true := by
      apply (included_exact _ _ _).mpr
      intro x I
      have E := List.mem_singleton.mp I
      exact ⟨x,E ▸ List.Mem.head _,M.refl x⟩
    change MasonAntichain.select (drop M) ((p::a)::(X.map (fun a=>p::a) ++ [[p]]))=_
    unfold prune at ih
    rw [MasonAntichain.select, ih]
    have H := MasonAntichain.hit_of_member (drop M) (p::a) [p] [[p]] d (.head _)
    rw [H]; rfl

theorem one (M : AtomModel) (p : Row) (U : Expr) :
    (MasonClauseScanBudget.scan (differs M (absorb p U) .bottom) (rows M (absorb p U) .bottom)).probes=1 := by
  rw [probes]
  have E : dnf (absorb p U)=(dnf U).map (fun a=>p::a) ++ [[p]] := by
    change (((dnf U).map (fun a=>p::a)) ++ []) ++ [[p]] = _
    rw [List.append_nil]
  rw [E,select_one]; rfl

def wide (p q : Row) : Nat → Expr
  | 0 => .top
  | n+1 => .meet (wide p q n) (.join (.atom p) (.atom q))

theorem wide_width (p q : Row) (n : Nat) : dnfWidth (wide p q n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change dnfWidth (wide p q n)*2=_
    rw [ih,Nat.pow_succ]

theorem unpruned (M : AtomModel) (p q r : Row) (n : Nat) :
    let A := absorb p (wide q r n)
    (MasonClauseScanBudget.scan (differs M A .bottom) (candidates M A .bottom)).probes=2^n+1 := by
  dsimp only
  rw [candidate_probes,dnf_width]
  change 1*dnfWidth (wide q r n)+1=_
  rw [Nat.one_mul,wide_width]

theorem optimal (M : AtomModel) (p : Row) (U : Expr) :
    ∃ w, audit M (absorb p U) .bottom = .best w := by
  cases E : audit M (absorb p U) .bottom with
  | best w => exact ⟨w,rfl⟩
  | same h =>
    have F := h (fun _=>true) (fun _=>rfl)
    change ((_ && MasonBooleanExpression1750.run (fun _=>true) U) || true)=false at F
    rw [Bool.or_true] at F
    contradiction

#print axioms one
#print axioms unpruned
#print axioms optimal
end CoefficientPole.MasonAbsorptionGap
