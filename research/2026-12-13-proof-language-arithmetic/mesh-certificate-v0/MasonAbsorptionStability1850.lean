import MasonRecursiveAbsorption1845
import MasonExpressionNFFixture1725
set_option autoImplicit false
namespace CoefficientPole.MasonAbsorptionStability
open MasonExpressionNF (Expr dnf)
open MasonExpressionNFFixture (dnfWidth dnf_width)
open MasonRecursiveAbsorption (compile certified)

def norm (A : Expr) := (compile A).out
def fuse : Expr → Expr → Expr
  | .meet X Y,B => if X=B then B else .join (.meet X Y) B
  | A,B => .join A B

theorem join_eq (A B : Expr) : norm (.join A B) = fuse (norm A) (norm B) := by
  unfold norm
  rw [compile]
  dsimp only
  generalize (compile A).out = x
  cases x <;> try rfl
  rename_i X Y
  conv => lhs; arg 1; whnf
  cases (MasonRecursiveAbsorption.instDecidableEqExpr_masonRecursiveAbsorption1845 X (compile B).out) with
  | isTrue h => rw [fuse, if_pos h]
  | isFalse h => rw [fuse, if_neg h]; rfl

theorem meet_eq (A B : Expr) : norm (.meet A B) = .meet (norm A) (norm B) := rfl

theorem stable (A : Expr) : norm (norm A) = norm A := by
  induction A with
  | meet A B ha hb => rw [meet_eq, meet_eq, ha, hb]
  | join A B ha hb =>
    rw [join_eq]
    generalize norm A = x at *
    cases x <;> try exact (join_eq _ _).trans (by rw [ha,hb])
    rename_i X Y
    by_cases h : X=norm B
    · rw [fuse,if_pos h,hb]
    · rw [fuse,if_neg h,join_eq,ha,hb,fuse,if_neg h]
  | _ => rfl

#print axioms stable

theorem fuse_width (A B : Expr) : dnfWidth (fuse A B) ≤ dnfWidth A + dnfWidth B := by
  cases A <;> try exact Nat.le_refl _
  rw [fuse]
  split
  · exact Nat.le_add_left _ _
  · exact Nat.le_refl _

theorem width (A : Expr) : dnfWidth (norm A) ≤ dnfWidth A := by
  induction A with
  | meet A B ha hb => rw [meet_eq]; exact Nat.mul_le_mul ha hb
  | join A B ha hb => rw [join_eq]; exact Nat.le_trans (fuse_width _ _) (Nat.add_le_add ha hb)
  | _ => exact Nat.le_refl _

theorem clauses (A : Expr) : (dnf (norm A)).length ≤ (dnf A).length := by
  rw [dnf_width,dnf_width]; exact width A
#print axioms clauses
#print axioms certified
end CoefficientPole.MasonAbsorptionStability
