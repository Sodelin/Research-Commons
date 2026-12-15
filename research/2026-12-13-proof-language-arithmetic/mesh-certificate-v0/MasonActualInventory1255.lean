import MasonCertifiedRadical1255
set_option autoImplicit false
namespace CoefficientPole.ActualFactorInventory
open IntegerRowArithmetic PolynomialPowerWronskian
open GlobalWronskianRow StockPolynomialPacking
open ListDegree (coefficients)
open IntegerDegree (Degree)

structure Item (a b c : List Int) where
  f : List Int
  order : Nat
  degree : Nat
  exact_degree : Degree (coefficients f) degree
  owned :
    (∃ p, ∀ k,coefficients (timesPower f p (order+1)) k=coefficients a k) ∨
    (∃ p, ∀ k,coefficients (timesPower f p (order+1)) k=coefficients b k) ∨
    (∃ p, ∀ k,coefficients (timesPower f p (order+1)) k=coefficients c k)

inductive Inventory (a b c : List Int) : List Int → Type where
  | leaf (i : Item a b c) : Inventory a b c (power i.f i.order)
  | fork {p q : List Int} : Inventory a b c p → Inventory a b c q →
      Bezout p q → Inventory a b c (product p q)

variable {a b c f : List Int}

def tree : {f : List Int} → Inventory a b c f → Tree f
  | _, .leaf i => .leaf (power i.f i.order)
  | _, .fork l r w => .fork (tree l) (tree r) w

def excess : {f : List Int} → Inventory a b c f → Nat
  | _, .leaf i => i.degree*i.order
  | _, .fork l r _ => excess l+excess r

def radical : {f : List Int} → Inventory a b c f → Nat
  | _, .leaf i => i.degree
  | _, .fork l r _ => radical l+radical r

theorem tree_count (tr : Inventory a b c f) : TreeDegree (tree tr) (excess tr) := by
  induction tr with
  | leaf i => exact FiniteFactorDegrees.power_degree i.f i.degree i.order i.exact_degree
  | fork l r _ hl hr => exact ⟨excess l,excess r,hl,hr,rfl⟩

private theorem leaf_live (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (i : Item a b c) : Nonempty (Divides (power i.f i.order) (row a b)) := by
  rcases i.owned with ⟨p,e⟩ | ⟨p,e⟩ | ⟨p,e⟩
  · exact ⟨lift (FinitePolynomialPacking.actual_left_receipt i.f p a b i.order e)⟩
  · exact ⟨lift (FinitePolynomialPacking.actual_right_receipt i.f p a b i.order e)⟩
  · exact ⟨lift (FinitePolynomialPacking.actual_sum_receipt i.f p a b c i.order rel e)⟩

theorem receipts (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (tr : Inventory a b c f) : Nonempty (Receipts (tree tr) (row a b)) := by
  induction tr with
  | leaf i => exact leaf_live rel i
  | fork l r _ hl hr =>
    obtain ⟨u⟩ := hl
    obtain ⟨v⟩ := hr
    exact ⟨⟨u,v⟩⟩

theorem certified_radical (tr : Inventory a b c f) (bez : Bezout a b)
    {i j k : Nat} (da : Degree (coefficients a) (i+1))
    (db : Degree (coefficients b) j) (dc : Degree (coefficients c) k)
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (complete : excess tr+radical tr=(i+1)+j+k) :
    i+1<radical tr ∧ j<radical tr ∧ k<radical tr := by
  obtain ⟨material⟩ := receipts rel tr
  exact CertifiedMasonRadical.three_degrees a b c f (tree tr) material bez da db dc
    rel (tree_count tr) complete

#print axioms tree_count
#print axioms receipts
#print axioms certified_radical
end CoefficientPole.ActualFactorInventory
