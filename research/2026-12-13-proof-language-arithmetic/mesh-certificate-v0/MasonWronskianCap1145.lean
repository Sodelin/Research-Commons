import MasonConvolutionDegree1145
import OrdinaryWronskianBridge1140
set_option autoImplicit false
namespace CoefficientPole.MasonWronskian
open CoefficientPole
variable {C : Type} {A : Rules C} {p q : Series C} {i j k : Nat}

def Cap (A : Rules C) (p q : Series C) (n : Nat) :=
  ∀ k, n<k → OrdinaryBalanced A p q k

theorem derivative_support (P : Degree.Bounded A p (i+1)) :
    Degree.Bounded A (OrdinaryProduct.derivative A p) i :=
  fun k h=>A.zeroWt (P _ (Nat.succ_lt_succ h))

theorem global_cap (P : Degree.Bounded A p (i+1)) (Q : Degree.Bounded A q (j+1)) :
    Cap A p q (i+j+1) := by
  intro k h
  have l := Degree.support_mul (derivative_support P) Q
  have r := Degree.support_mul P (derivative_support Q)
  have l' : i+(j+1)<k := h
  have r' : (i+1)+j<k := (Nat.succ_add i j).symm ▸ h
  exact A.equalZeros (l _ l') (r _ r')

/-- When both upper degrees are the same positive integer, the nominal
    leading ordinary Wronskian coefficient cancels even if the two
    leading coefficients are not units. -/
theorem matching_top (P : Degree.Bounded A p (i+1)) (Q : Degree.Bounded A q (i+1)) :
    OrdinaryBalanced A p q (i+i+1) := by
  have l := Degree.top_mul (derivative_support P) Q
  have r := Degree.top_mul P (derivative_support Q)
  have x := A.eLeft (i+1) (p (i+1)) (q (i+1))
  have y := A.eRight (i+1) (p (i+1)) (q (i+1))
  rw [Nat.succ_add] at r
  exact A.chain (A.chain l x) (A.sym (A.chain r y))

theorem equal_degree_cap (P : Degree.Bounded A p (i+1)) (Q : Degree.Bounded A q (i+1)) :
    Cap A p q (i+i) := by
  intro k h
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h) with l|l
  · exact global_cap P Q _ l
  · rw [←l]
    exact matching_top P Q

theorem index_bounded (c : Cap A p q k) (h : ¬OrdinaryBalanced A p q j) : j≤k :=
  Nat.le_of_not_lt (fun r=>h (c _ r))

/-- Joins the local and global tests without deriving distinct-root
    summation. An isolated root of order (n+1) contributes an exact
    local discrepancy at slot n, which cannot exceed a certificate cap. -/
theorem isolated_order_bounded (L : EulerProduct.Laws A) {n : Nat}
    (P : Vanish A p (n+1)) (nz : ¬A.Z (A.prod (p (n+1)) (q 0)))
    (cap : Cap A p q k) : n≤k :=
  index_bounded cap (isolated_root L P nz).2

#print axioms derivative_support
#print axioms global_cap
#print axioms matching_top
#print axioms equal_degree_cap
#print axioms isolated_order_bounded
end CoefficientPole.MasonWronskian
