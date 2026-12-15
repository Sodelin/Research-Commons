import MasonFirstWronskianMismatch1140
import MasonOrdinaryProduct
set_option autoImplicit false
namespace CoefficientPole.MasonWronskian
open CoefficientPole
variable {C : Type} {A : Rules C} {p q : Series C} {i j n : Nat}

open CoefficientPole.OrdinaryProduct (derivative)

def OrdinaryBalanced (A : Rules C) (p q : Series C) (n : Nat) :=
  A.eq (mul A (derivative A p) q n) (mul A p (derivative A q) n)

theorem relate (L : EulerProduct.Laws A) :
    Balanced A p q (n+1) ↔ OrdinaryBalanced A p q n := by
  have l := OrdinaryProduct.shift_left (euler A p) q (OrdinaryProduct.zero_index L (p 0)) n
  have r := OrdinaryProduct.shift_right L p (euler A q) (OrdinaryProduct.zero_index L (q 0)) n
  exact ⟨fun e=>A.chain (A.sym l) (A.chain e r),
    fun e=>A.chain l (A.chain e (A.sym r))⟩

theorem ordinary_first (L : EulerProduct.Laws A)
    (P : Vanish A p i) (Q : Vanish A q j) (pos : i+j=n+1)
    (nz : ¬A.Z (A.prod (p i) (q j))) (distinct : i≠j) :
    (∀ k, k<n → OrdinaryBalanced A p q k) ∧ ¬OrdinaryBalanced A p q n := by
  have h := first P Q nz distinct
  rw [pos] at h
  exact ⟨fun k kl=>(relate L).mp (h.1 _ (Nat.succ_lt_succ kl)),
    fun q=>h.2 ((relate L).mpr q)⟩

/-- In this difference-free coefficient language, zero-index
    additivity and faithful weights already rule out erasing
    a nonzero coefficient at a positive derivative index. -/
theorem positive_weight_survives (L : EulerProduct.Laws A) {x : C}
    (h : ¬A.Z x) (n : Nat) : ¬A.Z (A.wt (n+1) x) := by
  intro k
  have eq := A.equalZeros k (OrdinaryProduct.zero_index L x)
  exact Nat.noConfusion (A.faithful h eq)

theorem derivative_exact_order (L : EulerProduct.Laws A)
    (h : Vanish A p (n+1)) (e : ¬A.Z (p (n+1))) :
    Vanish A (derivative A p) n ∧ ¬A.Z (derivative A p n) :=
  ⟨OrdinaryProduct.lowers_vanishing p n h,positive_weight_survives L e n⟩

/-- The local Mason witness: a multiplicity (n+1) of the first input
    at a center where the second is a unit contributes exactly (n)
    vanishing ordinary Wronskian slots, then a first nonzero test. -/
theorem isolated_root (L : EulerProduct.Laws A)
    (P : Vanish A p (n+1)) (nz : ¬A.Z (A.prod (p (n+1)) (q 0))) :
    (∀ k, k<n → OrdinaryBalanced A p q k) ∧ ¬OrdinaryBalanced A p q n := by
  exact ordinary_first L P (fun _ h=>False.elim (Nat.not_lt_zero _ h))
    (Nat.add_zero _) nz (fun e=>Nat.noConfusion e)

#print axioms isolated_root
#print axioms positive_weight_survives
#print axioms derivative_exact_order
#print axioms relate
#print axioms ordinary_first
end CoefficientPole.MasonWronskian
