import ExecutableRawDecision1945
set_option autoImplicit false
namespace CoefficientPole.ScannerAudit2205
open ModulusZone (Value)
open WindowSlope (le)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)

def profile (p : Row) (a b : Value) : Option (Int × Int × Int × Nat) :=
  match MasonBasisCoverage.classify p.num with
  | .identicallyZero _ _ => none
  | .nonzero _ _ B _ =>
    let f := FiniteSquarefreeDecision.form B
    let k := MarginScaleTransfer.endpoint_scale (RationalProgram.eval f a) (RationalProgram.eval f b)
    let n := ComputedGuardBudget.compute B a b k
    let s := max (RationalProgram.need a b f (2*n)) (RationalProgram.need a b f n)
    some (k,n,s,ExecutableStepMesh.fuel s a b)

def row (cs : List Int) : Row := ⟨cs,1,by decide⟩
#eval profile (row [1]) (atom 0) (atom 1)
#eval profile (row [1,1]) (atom 0) (atom 1)
#eval profile (row [1,0,1]) (atom 0) (atom 1)
#eval profile (row [1,-2,2]) (atom 0) (atom 1)
#eval profile (row [1,0,-4,0,4]) (atom 0) (atom 1)
#eval profile (row [1,1]) (atom 10) (atom 11)
#eval profile (row [1,1]) (atom 100) (atom 101)

theorem constant_profile : profile (row [1]) (atom 0) (atom 1) = some (2,944,22658,22658) := by decide
theorem linear_profile : profile (row [1,1]) (atom 0) (atom 1) = some (2,148288,77109763,77109763) := by decide
theorem quadratic_profile : profile (row [1,0,1]) (atom 0) (atom 1) =
    some (2,44850960,1235374842244,1235374842244) := by decide

theorem width_requires_leaves {k : Int} {a b : Value} (g : StepMesh.Grid k a b) :
    k*(b.v*a.d-a.v*b.d) < (ExecutableStepMesh.count g : Int)*(a.d*b.d) := by
  induction g with
  | @leaf x y O N =>
    change k*(y.v*x.d-x.v*y.d) < 1*(x.d*y.d)
    rw [Int.one_mul]
    exact Int.lt_of_not_ge N
  | @join x y z l r L R =>
    have A := Int.mul_lt_mul_of_pos_right L z.pos
    have B := Int.mul_lt_mul_of_pos_right R x.pos
    have C := Int.add_lt_add A B
    change k*(z.v*x.d-x.v*z.d) < (((ExecutableStepMesh.count l + ExecutableStepMesh.count r : Nat) : Int))*(x.d*z.d)
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt y.pos)
    simp only [Int.natCast_add, Int.add_mul,Int.mul_sub,Int.sub_mul, Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at C ⊢
    simp only [Int.mul_add,Int.add_mul,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] at C ⊢
    omega

theorem linear_full_mesh_lower (g : StepMesh.Grid 77109763 (atom 0) (atom 1)) :
    77109764 ≤ ExecutableStepMesh.count g := by
  have H := width_requires_leaves g
  simp only [atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero] at H
  omega
#print axioms linear_profile
#print axioms quadratic_profile
#print axioms width_requires_leaves
#print axioms linear_full_mesh_lower
end CoefficientPole.ScannerAudit2205
