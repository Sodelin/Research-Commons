import MasonExpressionNF1725
set_option autoImplicit false
namespace CoefficientPole.MasonExpressionNFFixture
open MasonExpressionNF (Expr eval dnf cnf evalD evalC exact_dnf exact_cnf)
open ListDegree (coefficients)

def mixed : Expr :=
  .meet (.join (.atom [-2,-2]) (.atom [3,3])) (.atom [4,4])

theorem dnf_rows : dnf mixed=[[[-2,-2],[4,4]],[[3,3],[4,4]]] := rfl

theorem cnf_rows : cnf mixed=[[[-2,-2],[3,3]],[[4,4]]] := rfl

theorem evaluated : eval mixed=[2,2] := rfl

theorem exact_fixture (k : Nat) :
    coefficients (evalD (dnf mixed)) k=coefficients [2,2] k ∧
    coefficients (evalC (cnf mixed)) k=coefficients [2,2] k :=
  ⟨(exact_dnf mixed k).trans (congrArg (fun p=>coefficients p k) evaluated),
    (exact_cnf mixed k).trans (congrArg (fun p=>coefficients p k) evaluated)⟩

private theorem merge_width (A B : MasonExpressionNF.Clauses) :
    (MasonExpressionNF.merge A B).length=A.length*B.length := by
  induction A with
  | nil => exact (Nat.zero_mul _).symm
  | cons a A ih =>
    change (B.map (a++·) ++ MasonExpressionNF.merge A B).length=A.length.succ*B.length
    rw [List.length_append,List.length_map,ih,Nat.succ_mul,Nat.add_comm]

def dnfWidth : Expr → Nat
  | .atom _ => 1
  | .bottom => 0
  | .top => 1
  | .meet a b => dnfWidth a*dnfWidth b
  | .join a b => dnfWidth a+dnfWidth b

def cnfWidth : Expr → Nat
  | .atom _ => 1
  | .bottom => 1
  | .top => 0
  | .meet a b => cnfWidth a+cnfWidth b
  | .join a b => cnfWidth a*cnfWidth b

theorem dnf_width (E : Expr) : (dnf E).length=dnfWidth E := by
  induction E with
  | atom _ => rfl
  | bottom => rfl
  | top => rfl
  | meet A B a b =>
    change (MasonExpressionNF.merge (dnf A) (dnf B)).length=dnfWidth A*dnfWidth B
    rw [merge_width,a,b]
  | join A B a b =>
    change (dnf A++dnf B).length=dnfWidth A+dnfWidth B
    rw [List.length_append,a,b]

theorem cnf_width (E : Expr) : (cnf E).length=cnfWidth E := by
  induction E with
  | atom _ => rfl
  | bottom => rfl
  | top => rfl
  | meet A B a b =>
    change (cnf A++cnf B).length=cnfWidth A+cnfWidth B
    rw [List.length_append,a,b]
  | join A B a b =>
    change (MasonExpressionNF.merge (cnf A) (cnf B)).length=cnfWidth A*cnfWidth B
    rw [merge_width,a,b]

#print axioms dnf_width
#print axioms cnf_width
#print axioms dnf_rows
#print axioms cnf_rows
#print axioms evaluated
#print axioms exact_fixture
end CoefficientPole.MasonExpressionNFFixture
