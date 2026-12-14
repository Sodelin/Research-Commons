import BoundaryArea
set_option autoImplicit false
namespace BoundaryArea

-- Exact 3-by-4 test with rational metric lengths and integer diameter.
def box : Nat → Pt
  | 0 => (0,0)
  | 1 => (3,0)
  | 2 => (3,4)
  | 3 => (0,4)
  | _ => (0,0)
def lens : Nat → Int
  | 0 => 3
  | 1 => 4
  | 2 => 3
  | _ => 4

theorem diameter_box (K : Int) (x y : Pt)
    (h1 : 0≤x.1) (h2 : x.1≤3*K) (h3 : 0≤x.2) (h4 : x.2≤4*K)
    (k1 : 0≤y.1) (k2 : y.1≤3*K) (k3 : 0≤y.2) (k4 : y.2≤4*K) :
    norm2 (sub x y) ≤ sq (5*K) := by
  have lim (a b : Int) (l : -b≤a) (r : a≤b) : sq a≤sq b := by
    have h := Int.mul_nonneg (show 0≤b-a by omega) (show 0≤b+a by omega)
    simp only [sq,Int.sub_mul,Int.mul_sub,Int.add_mul,Int.mul_add,Int.mul_comm] at h ⊢
    omega
  have p : sq (3*K)+sq (4*K)=sq (5*K) := by
    rw [sqprod,sqprod,sqprod,←Int.add_mul]; rfl
  rw [←p]
  dsimp only [norm2,sub]
  exact Int.add_le_add (lim _ (3*K) (by omega : -(3*K)≤x.1-y.1) (by omega))
    (lim _ (4*K) (by omega : -(4*K)≤x.2-y.2) (by omega))

theorem rectangle_failure :
    box 4 = box 0 ∧
    (∀ i : Fin 4, 0≤lens i ∧ sq (lens i) = norm2 (sub (box (i.val+1)) (box i))) ∧
    norm2 (sub (box 2) (box 0)) = sq 5 ∧
    total lens 4 = 14 ∧ twiceSigned box 4 = 24 ∧
    2*twiceSigned box 4 < 5*total lens 4 := by decide

#print axioms diameter_box
#print axioms rectangle_failure
end BoundaryArea
