import EllipseBounds
set_option autoImplicit false
namespace EllipseChord
abbrev Vec := Int × Int
def norm2 (u : Vec) := sq u.1 + sq u.2
def dot (u v : Vec) := u.1*v.1+u.2*v.2
def wedge (u v : Vec) := u.1*v.2-u.2*v.1
def plus (u v : Vec) : Vec := (u.1+v.1,u.2+v.2)

theorem dot_bound (u v : Vec) : sq (dot u v)≤norm2 u*norm2 v := by
  have h := sq_nonneg (wedge u v)
  have eq : sq (dot u v)+sq (wedge u v) = norm2 u*norm2 v := by
    simp only [sq,dot,wedge,norm2,Int.mul_add,Int.add_mul,Int.mul_sub,Int.sub_mul,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  omega

theorem square_order {x y : Int} (hy : 0≤y) (h : sq x≤sq y) : x≤y := by
  apply Int.le_of_not_gt
  intro k
  have h₁ := Int.mul_lt_mul_of_pos_right k (show 0<x by omega)
  have h₂ := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt k) hy
  exact Int.not_lt.mpr h (Int.lt_of_le_of_lt h₂ h₁)

-- Rounded positive upper receipts are closed under joining two vectors.
-- This is the finite triangle inequality before defining square roots.
theorem triangle_upper (u v : Vec) (Q U V : Int)
    (hU : 0≤U) (hV : 0≤V)
    (rU : sq Q*norm2 u≤sq U) (rV : sq Q*norm2 v≤sq V) :
    sq Q*norm2 (plus u v)≤sq (U+V) := by
  have nn (w : Vec) : 0≤norm2 w := Int.add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hs : sq (sq Q*dot u v)≤sq (U*V) := by
    have l := Int.mul_le_mul_of_nonneg_left (dot_bound u v) (sq_nonneg (sq Q))
    have r := Int.le_trans
      (Int.mul_le_mul_of_nonneg_right rU (Int.mul_nonneg (sq_nonneg Q) (nn v)))
      (Int.mul_le_mul_of_nonneg_left rV (sq_nonneg U))
    have k := Int.le_trans l (by simpa only [sq,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using r)
    simpa only [sq,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using k
  have d := square_order (Int.mul_nonneg hU hV) hs
  have split : norm2 (plus u v) = norm2 u+norm2 v+2*dot u v := by
    simp only [norm2,plus,dot,sq,show (2:Int)=1+1 by rfl,Int.add_mul,Int.mul_add,
      Int.mul_one,Int.one_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
    omega
  rw [split]
  simp only [sq,Int.add_mul,Int.mul_add,show (2:Int)=1+1 by rfl,Int.mul_one,Int.one_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at rU rV d ⊢
  omega

#print axioms triangle_upper
end EllipseChord
