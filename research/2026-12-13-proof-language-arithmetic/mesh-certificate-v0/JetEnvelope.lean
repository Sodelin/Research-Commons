import ReverseResidual1943
import RationalVerifier
set_option autoImplicit false
namespace ReverseResidual1943
open ModulusZone (Value)
open RationalProgram (Form Safe eval Away)
open PoleFixture (In)
open AdjacentSplice (Same)
variable {a b : Value} {f : Form} {d x y k i j : Int}

def absI (z : Int) : Int := (z.natAbs:Int)
theorem nonneg (z : Int) : 0≤absI z := Int.ofNat_nonneg _
theorem norm_pos {z : Int} (h : z≠0) : 0<absI z := Int.ofNat_pos.mpr (Int.natAbs_pos.mpr h)
theorem norm_mul (x y : Int) : absI (x*y) = absI x * absI y := by
  unfold absI; rw [Int.natAbs_mul,Int.ofNat_mul]
theorem norm_add (x y : Int) : absI (x+y) ≤ absI x + absI y :=
  Int.ofNat_le.mpr (Int.natAbs_add_le x y)
theorem norm_sub (x y : Int) : absI (x-y) ≤ absI x + absI y :=
  Int.ofNat_le.mpr (Int.natAbs_sub_le x y)
theorem prod {u v l r : Int} (a : absI u ≤ l) (b : absI v ≤ r) :
    absI (u*v) ≤ l*r := by
  rw [norm_mul]
  exact Int.mul_le_mul a b (nonneg _) (Int.le_trans (nonneg _) a)
theorem plus {u v l r : Int} (a : absI u ≤ l) (b : absI v ≤ r) :
    absI (u+v) ≤ l+r := Int.le_trans (norm_add _ _) (Int.add_le_add a b)
theorem minus {u v l r : Int} (a : absI u ≤ l) (b : absI v ≤ r) :
    absI (u-v) ≤ l+r := Int.le_trans (norm_sub _ _) (Int.add_le_add a b)

-- Homogeneous jet with scaled first and second divided differences.
structure Jet (d x y M : Int) (p : Poly) : Prop where
  atX : absI (val p x) ≤ M
  atY : absI (val p y) ≤ M
  atD : absI (d*edge p x x) ≤ M
  atE : absI (d*edge p x y) ≤ M
  atB : absI (d*d*bend p x y) ≤ M

variable {M N : Int} {p q : Poly}
theorem Jet.nonnegative (h : Jet d x y M p) : 0 ≤ M := Int.le_trans (nonneg _) h.atX

theorem Jet.enlarge (h : Jet d x y M p) (z : M≤N) : Jet d x y N p :=
  ⟨Int.le_trans h.atX z, Int.le_trans h.atY z, Int.le_trans h.atD z,
    Int.le_trans h.atE z, Int.le_trans h.atB z⟩

theorem Jet.sum (a : Jet d x y M p) (b : Jet d x y N q) : Jet d x y (M+N) (.sum p q) := by
  refine ⟨plus a.atX b.atX,plus a.atY b.atY,?_,?_,?_⟩
  · rw [edge,Int.mul_add];exact plus a.atD b.atD
  · rw [edge,Int.mul_add];exact plus a.atE b.atE
  rw [bend,Int.mul_add]; exact plus a.atB b.atB

private theorem pairExpand (d A B C D : Int) : d*(A*B+C*D) = (d*A)*B+C*(d*D) := by
  rw [Int.mul_add,←Int.mul_assoc,Int.mul_left_comm d C]

theorem Jet.product (a : Jet d x y M p) (b : Jet d x y N q) :
    Jet d x y (3*(M*N)) (.prod p q) := by
  have w := Int.mul_nonneg a.nonnegative b.nonnegative
  have l : M*N ≤ 3*(M*N) := by omega
  have u : M*N+M*N ≤ 3*(M*N) := by omega
  refine ⟨Int.le_trans (prod a.atX b.atX) l, Int.le_trans (prod a.atY b.atY) l,?_,?_,?_⟩
  · rw [edge,pairExpand]
    exact Int.le_trans (plus (prod a.atD b.atX) (prod a.atX b.atD)) u
  · rw [edge,pairExpand]
    exact Int.le_trans (plus (prod a.atE b.atY) (prod a.atX b.atE)) u
  have e (A B C D E F : Int) :
      d*d*(A*B+C*D+E*F) = (d*d*A)*B+(d*C)*(d*D)+E*(d*d*F) := by
    simp only [Int.mul_add]
    congr 1
    · congr 1 <;> ac_rfl
    ac_rfl
  rw [bend,e]
  exact Int.le_trans (plus (plus (prod a.atB b.atY) (prod a.atD b.atE)) (prod a.atX b.atB))
    (by omega)

#print axioms Jet.sum
#print axioms Jet.product
end ReverseResidual1943
