import UnevenTriangle
import UnevenGuards
set_option autoImplicit false
namespace EdgeOverlay
open GaussianCleared TriangleResidual DirectContourSums
variable {a h k : G}

def denom (x : Mesh a h) (i : Nat) : Int :=
  let D := normSq (atTag a h x.d (x.t i))
  if 0 < D then D else 1

def cellStock (x : Mesh a h) := product (denom x) x.n

theorem cellStock_pos (x : Mesh a h) : 0 < cellStock x :=
  product_pos _ _ (fun i => by unfold denom; dsimp only; split <;> omega)

def receipt (x : Mesh a h) (R : Int) (i : Nat) : G :=
  mul (mul (R / denom x i, 0) (step (x.x (i+1)-x.x i) h))
    (conj (atTag a h x.d (x.t i)))

theorem supplyCells (x : Mesh a h) {R : Int} (hr : cellStock x ∣ R) :
    Cells x R (receipt x R) := by
  intro i hi
  have hp := Int.lt_of_lt_of_le (Int.mul_pos x.hd x.hd) (x.guard i hi)
  have eq : denom x i = normSq (atTag a h x.d (x.t i)) := if_pos hp
  have dv := Int.dvd_trans (factor (denom x) x.n i hi) hr
  unfold receipt pay
  rw [assoc,comm (conj _),inv_exact,comm _ (normSq _,0),←assoc,←eq]
  rw [show mul (denom x i,0) (R/denom x i,0)=(R,0) by
    simp only [mul,Int.zero_mul,Int.mul_zero,Int.sub_zero,Int.add_zero,Int.mul_ediv_cancel' dv]]

def common (x : Mesh a h) (y : Mesh a k) (w : Mesh (add a h) (sub k h)) :=
  cellStock x * (cellStock y * cellStock w)

theorem common_spec (x : Mesh a h) (y : Mesh a k) (w : Mesh (add a h) (sub k h)) :
    let R := common x y w
    0 < R ∧ Cells x R (receipt x R) ∧ Cells y R (receipt y R) ∧ Cells w R (receipt w R) :=
  ⟨Int.mul_pos (cellStock_pos x) (Int.mul_pos (cellStock_pos y) (cellStock_pos w)),
    supplyCells x (Int.dvd_mul_right _ _),
    supplyCells y (Int.dvd_trans (Int.dvd_mul_right _ _) (Int.dvd_mul_left _ _)),
    supplyCells w (Int.dvd_trans (Int.dvd_mul_left _ _) (Int.dvd_mul_left _ _))⟩

theorem triangle_auto (n : Nat) (hn : 0<n) (sep : protectedGrid n a h k)
    (x : Mesh a h) (y : Mesh a k) (w : Mesh (add a h) (sub k h))
    (fx : x.H*n≤x.d) (fy : y.H*n≤y.d) (fw : w.H*n≤w.d) (im : Bool) :
    let R := common x y w
    let E := R*(2*budget h k+2*n*(C h+C (sub k h)+C k))
    let F := (n:Int)*n*(read (receipt x R) x.n im+read (receipt w R) w.n im-read (receipt y R) y.n im)
    0<R ∧ -E≤F ∧ F≤E := by
  obtain ⟨hr,px,py,pw⟩ := common_spec x y w
  exact ⟨hr,triangle n hn sep hr px py pw fx fy fw im⟩

#print axioms supplyCells
#print axioms common_spec
#print axioms triangle_auto
end EdgeOverlay
