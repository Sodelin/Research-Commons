import MasonIntegerCoefficients
set_option autoImplicit false
namespace CoefficientPole.Degree
open CoefficientPole
variable {C : Type} {A : Rules C} {p q : Series C} {i j k : Nat}

def Bounded (A : Rules C) (p : Series C) (n : Nat) :=
  ∀ k, n<k → A.Z (p k)

def Exact (A : Rules C) (p : Series C) (n : Nat) := Bounded A p n ∧ ¬A.Z (p n)

private theorem all_zero_left (h : ∀ n, A.Z (p n)) (q : Series C) (n : Nat) :
    A.Z (mul A p q n) := by
  induction n generalizing p with
  | zero => exact A.leftMul (h 0)
  | succ n ih => exact A.erase (A.left (A.leftMul (h 0))) (ih (fun k=>h (k+1)))

theorem support_mul (P : Bounded A p i) (Q : Bounded A q j) :
    Bounded A (mul A p q) (i+j) := by
  induction i generalizing p with
  | zero =>
    intro k h
    have qk := Q k ((Nat.zero_add j) ▸ h)
    cases k with
    | zero => exact A.rightMul qk
    | succ k =>
      exact A.erase (A.left (A.rightMul qk))
        (all_zero_left (p:=tail p) (fun n=>P _ (Nat.zero_lt_succ n)) _ _)
  | succ i ih =>
    have t : Bounded A (tail p) i := fun k h=>P _ (Nat.succ_lt_succ h)
    intro k h
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k =>
      have z : i+j<k := Nat.lt_of_succ_lt_succ ((Nat.succ_add i j) ▸ h)
      have qk : j<k+1 := Nat.lt_of_le_of_lt (Nat.le_add_left j (i+1)) h
      exact A.erase (A.left (A.rightMul (Q _ qk))) (ih t _ z)

theorem top_mul (P : Bounded A p i) (Q : Bounded A q j) :
    A.eq (mul A p q (i+j)) (A.prod (p i) (q j)) := by
  induction i generalizing p with
  | zero =>
    rw [Nat.zero_add]
    cases j with
    | zero => exact A.refl _
    | succ j => exact A.right (all_zero_left (p:=tail p) (fun n=>P _ (Nat.zero_lt_succ n)) _ _)
  | succ i ih =>
    have t : Bounded A (tail p) i := fun k h=>P _ (Nat.succ_lt_succ h)
    rw [Nat.succ_add]
    have Z : A.Z (q (i+j+1)) := Q _ (Nat.lt_of_le_of_lt (Nat.le_add_left j i) (Nat.lt_succ_self _))
    exact A.chain (A.left (A.rightMul Z)) (ih t)

theorem exact_mul (P : Bounded A p i) (Q : Bounded A q j)
    (h : ¬A.Z (A.prod (p i) (q j))) : Exact A (mul A p q) (i+j) :=
  ⟨support_mul P Q,fun z=>h (A.erase (A.sym (top_mul P Q)) z)⟩

/-- A support cap and a local leading witness for the same materialized
    convolution cannot contradict one another. -/
theorem order_below_cap (P : Vanish A p i) (Q : Vanish A q j)
    (h : ¬A.Z (A.prod (p i) (q j))) (cap : Bounded A (mul A p q) k) : i+j≤k := by
  apply Nat.le_of_not_lt
  intro l
  exact h (A.erase (A.sym (leading P Q).2) (cap _ l))

/-- Finite products keep the evidence for each factor rather than
    assuming a factorization procedure. Lower and upper counts are
    added separately along the certificate tree. -/
inductive ProductTree (C : Type)
  | leaf : Series C → Nat → Nat → ProductTree C
  | branch : ProductTree C → ProductTree C → ProductTree C

namespace ProductTree

def read (A : Rules C) : ProductTree C → Series C
  | .leaf p _ _ => p
  | .branch l r => mul A (read A l) (read A r)

def lo : ProductTree C → Nat
  | .leaf _ l _ => l
  | .branch l r => lo l+lo r

def hi : ProductTree C → Nat
  | .leaf _ _ h => h
  | .branch l r => hi l+hi r

def Valid (A : Rules C) : ProductTree C → Prop
  | .leaf p l h => Vanish A p l ∧ ¬A.Z (p l) ∧ Exact A p h
  | .branch l r => Valid A l ∧ Valid A r

theorem checked_product (domain : ∀ x y, ¬A.Z x → ¬A.Z y → ¬A.Z (A.prod x y))
    (t : ProductTree C) (ok : Valid A t) :
    Vanish A (read A t) (lo t) ∧ ¬A.Z (read A t (lo t)) ∧ Exact A (read A t) (hi t) := by
  induction t with
  | leaf p l h => exact ok
  | branch l r L R =>
    obtain ⟨lv,ln,lu⟩ := L ok.1
    obtain ⟨rv,rn,ru⟩ := R ok.2
    have v := leading lv rv
    exact ⟨v.1,fun z=>domain _ _ ln rn (A.erase (A.sym v.2) z),
      exact_mul lu.1 ru.1 (domain _ _ lu.2 ru.2)⟩

theorem sum_orders_below (domain : ∀ x y, ¬A.Z x → ¬A.Z y → ¬A.Z (A.prod x y))
    (t : ProductTree C) (ok : Valid A t) {q : Series C} (k : Nat)
    (eq : ∀ n, A.eq (read A t n) (q n)) (cap : Bounded A q k) :
    lo t≤k := by
  have nz := (checked_product domain t ok).2.1
  exact Nat.le_of_not_lt (fun bad=>nz (A.erase (eq _) (cap _ bad)))

end ProductTree

#print axioms ProductTree.checked_product
#print axioms ProductTree.sum_orders_below
#print axioms support_mul
#print axioms top_mul
#print axioms exact_mul
#print axioms order_below_cap
end CoefficientPole.Degree
