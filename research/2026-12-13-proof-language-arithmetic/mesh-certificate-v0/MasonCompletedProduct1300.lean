import MasonActualInventory1255
set_option autoImplicit false
namespace CoefficientPole.CompletedFactorInventory
open ActualFactorInventory
open IntegerRowArithmetic PolynomialPowerWronskian
open IntegerDegree (Degree)
open ListDegree (coefficients)
open StockPolynomialPacking (Bezout)
variable {a b c f : List Int}

/-- The radical inventory stores excess powers. Raising each entry by
    one gives the full grouped factor product for source exhaustion. -/
def fullRow : {f : List Int} → Inventory a b c f → List Int
  | _, .leaf x => power x.f (x.order+1)
  | _, .fork u v _ => product (fullRow u) (fullRow v)

private theorem shuffle (a b c d : Nat) : a+b+(c+d)=a+c+(b+d) := by
  rw [Nat.add_assoc a b,Nat.add_assoc a c,←Nat.add_assoc b c,Nat.add_comm b c,Nat.add_assoc c b]

theorem full_degree (tr : Inventory a b c f) :
    Degree (coefficients (fullRow tr)) (excess tr+radical tr) := by
  induction tr with
  | leaf x =>
    have e := FiniteFactorDegrees.power_degree x.f x.degree (x.order+1) x.exact_degree
    rw [Nat.mul_succ] at e
    exact e
  | fork u v _ hu hv =>
    change Degree (coefficients (product (fullRow u) (fullRow v)))
      ((excess u + excess v)+(radical u+radical v))
    exact (shuffle _ _ _ _).symm ▸ FinitePolynomialPacking.product_degree hu hv

private theorem degree_congr {p q : List Int} {i : Nat}
    (eq : ∀ k, coefficients p k=coefficients q k)
    (h : Degree (coefficients q) i) : Degree (coefficients p) i :=
  ⟨fun k e=>(eq k).trans (h.1 k e),fun z=>h.2 ((eq i).symm.trans z)⟩

private theorem degree_unique {p : List Int} {i j : Nat}
    (a : Degree (coefficients p) i) (b : Degree (coefficients p) j) : i=j :=
  Nat.le_antisymm (Nat.le_of_not_lt (fun h=>a.2 (b.1 _ h)))
    (Nat.le_of_not_lt (fun h=>b.2 (a.1 _ h)))

/-- An actual equality of the full source product to a nonzero scalar
    multiple of the recovered factors supplies the degree budget identity. -/
theorem account_from_product (tr : Inventory a b c f) {i j k : Nat}
    (da : Degree (coefficients a) i) (db : Degree (coefficients b) j)
    (dc : Degree (coefficients c) k)
    {stock : Int} (live : stock≠0)
    (eq : ∀ n,coefficients (product (product a b) c) n=coefficients (scale stock (fullRow tr)) n) :
    excess tr+radical tr=i+j+k := by
  have L := FinitePolynomialPacking.product_degree (FinitePolynomialPacking.product_degree da db) dc
  have R := FiniteFactorDegrees.scale_degree stock live (fullRow tr) (excess tr+radical tr)
  exact degree_unique (degree_congr eq (R.mpr (full_degree tr))) L

theorem certified_full_product (tr : Inventory a b c f) (bez : Bezout a b)
    {i j k : Nat} (da : Degree (coefficients a) (i+1)) (db : Degree (coefficients b) j)
    (dc : Degree (coefficients c) k)
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    {stock : Int} (live : stock≠0)
    (eq : ∀ n,coefficients (product (product a b) c) n=coefficients (scale stock (fullRow tr)) n) :
    i+1<radical tr ∧ j<radical tr ∧ k<radical tr :=
  certified_radical tr bez da db dc rel (account_from_product tr da db dc live eq)

#print axioms full_degree
#print axioms account_from_product
#print axioms certified_full_product
end CoefficientPole.CompletedFactorInventory
