import MasonEulerProduct
set_option autoImplicit false
namespace CoefficientPole.OrdinaryProduct
open EulerProduct (Laws leibniz)

variable {C : Type} {A : Rules C}

def derivative (A : Rules C) (p : Series C) : Series C := tail (euler A p)

theorem zero_index (L : Laws A) (x : C) : A.Z (A.wt 0 x) := by
  have h := L.index 0 0 x
  exact A.absorb h

theorem shift_left (p q : Series C) (h : A.Z (p 0)) (n : Nat) :
    A.eq (mul A p q (n+1)) (mul A (tail p) q n) :=
  A.left (A.leftMul h)

theorem shift_right (L : Laws A) (p q : Series C) (h : A.Z (q 0)) (n : Nat) :
    A.eq (mul A p q (n+1)) (mul A p (tail q) n) := by
  induction n generalizing p with
  | zero => exact A.right (A.rightMul h)
  | succ n ih => exact L.addRight (ih (tail p))

theorem product_rule (L : Laws A) (p q : Series C) (n : Nat) :
    A.eq (derivative A (mul A p q) n)
      (A.add (mul A (derivative A p) q n) (mul A p (derivative A q) n)) := by
  have x := leibniz L p q (n+1)
  have l := shift_left (euler A p) q (zero_index L (p 0)) n
  have r := shift_right L p (euler A q) (zero_index L (q 0)) n
  exact A.chain x (A.chain (A.addEq l) (L.addRight r))

theorem lowers_vanishing (p : Series C) (i : Nat) (h : Vanish A p (i+1)) :
    Vanish A (derivative A p) i :=
  fun k h₀=>A.zeroWt (h (k+1) (Nat.succ_lt_succ h₀))

theorem sharp_lowering (p : Series C) (i : Nat) (h : Vanish A p (i+1)) :
    (Vanish A (derivative A p) i ∧ ¬A.Z (derivative A p i)) ↔
      ¬A.Z (A.wt (i+1) (p (i+1))) :=
  ⟨fun j=>j.2,fun j=>⟨lowers_vanishing p i h,j⟩⟩

theorem nonzero_scale_lowering (p : Series C) (i : Nat) (h : Vanish A p (i+1))
    (lead : ¬A.Z (p (i+1)))
    (scale : ¬A.Z (p (i+1)) → ¬A.Z (A.wt (i+1) (p (i+1)))) :
    Vanish A (derivative A p) i ∧ ¬A.Z (derivative A p i) :=
  (sharp_lowering p i h).mpr (scale lead)

theorem product_lowers (p q : Series C) (i j : Nat)
    (hp : Vanish A p (i+1)) (hq : Vanish A q j) :
    Vanish A (derivative A (mul A p q)) (i+j) := by
  have h := (leading hp hq).1
  rw [Nat.succ_add] at h
  exact lowers_vanishing _ _ h

#print axioms zero_index
#print axioms shift_right
#print axioms product_rule
#print axioms sharp_lowering
#print axioms product_lowers
end CoefficientPole.OrdinaryProduct

