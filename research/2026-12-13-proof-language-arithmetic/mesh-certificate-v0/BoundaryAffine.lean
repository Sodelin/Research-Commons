import BoundaryArea
set_option autoImplicit false
namespace BoundaryArea

structure Mat where
  a : Int
  b : Int
  c : Int
  d : Int

def applyMat (M : Mat) (x : Pt) : Pt :=
  (M.a*x.1+M.b*x.2,M.c*x.1+M.d*x.2)
def jacobian (M : Mat) := M.a*M.d-M.b*M.c

theorem det_push (M : Mat) (x y : Pt) :
    det (applyMat M x) (applyMat M y)=jacobian M*det x y := by
  simp only [applyMat,jacobian,det,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
    Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

-- The finite area scaling is a determinant law, not a perimeter law.
-- In particular one horizontal stretch and one vertical stretch act by
-- their product, even if the boundary is given with a winding sign.
theorem twice_push (M : Mat) (x : Nat → Pt) (n : Nat) :
    twiceSigned (fun i => applyMat M (x i)) n=jacobian M*twiceSigned x n := by
  unfold twiceSigned
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total,ih,Int.mul_add]
    rw [det_push]

theorem ellipse_push (a b : Int) (x : Nat → Pt) (n : Nat) :
    twiceSigned (fun i => (a*(x i).1,b*(x i).2)) n=(a*b)*twiceSigned x n := by
  simpa only [applyMat,jacobian,Int.zero_mul,Int.mul_zero,Int.add_zero,
    Int.zero_add,Int.sub_zero] using twice_push ⟨a,0,0,b⟩ x n

#print axioms det_push
#print axioms twice_push
#print axioms ellipse_push
end BoundaryArea
