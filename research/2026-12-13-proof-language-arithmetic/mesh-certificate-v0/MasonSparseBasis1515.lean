import MasonBasisProperties1450
set_option autoImplicit false
namespace CoefficientPole.StockSparseBasis
open MasonBasisProperties (Compact)
open MasonNestedPairwise (Each)
open ListDegree (lastDegree last_exact coefficients)
open IntegerRowArithmetic (product product_eval eval_identifies)
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open MasonRawMultiplicityBasis (powers)
open PairArithmetic

abbrev Entry := Nat × List Int

/-- Check the actual coefficient degree, erasing only empty/constant
    slots; the counter advances even on erasure. -/
def compact (n : Nat) : List (List Int) → List Entry
  | [] => []
  | p::ps =>
    match lastDegree p with
    | some (_+1) => (n,p)::compact (n+1) ps
    | _ => compact (n+1) ps

def taggedProduct : List Entry → List Int
  | [] => [1]
  | (n,p)::ps => product (power p n) (taggedProduct ps)

private theorem unit_eval (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem unitPower (x : Int) (n : Nat) : eval x (power [1] n)=1 := by
  induction n with
  | zero => exact unit_eval _
  | succ n ih =>
    change eval x (product [1] (power [1] n))=1
    rw [product_eval,unit_eval,Int.one_mul,ih]

/-- The positive leading, tight, content-one degree-zero row is
    literally the unit, not merely some nonzero scalar. -/
theorem constant_unit {p : List Int} (C : Compact p) (d : C.degree=0) : p=[1] := by
  have t := C.tight
  rw [d] at t
  cases p with
  | nil => cases t
  | cons x ps =>
    cases ps with
    | cons z zs => cases t
    | nil =>
      have H := C.primitive
      change Nat.gcd x.natAbs 0=1 at H
      rw [Nat.gcd_zero_right] at H
      have P := C.lead
      rw [d] at P
      change 0 < x at P
      cases x with
      | ofNat n =>
        change n=1 at H
        rw [H]
        rfl
      | negSucc n =>
        exact False.elim (SignedOrderCore.noLt (Int.le_of_lt (Int.negSucc_lt_zero n)) P)

theorem compact_eval {ps : List (List Int)} (C : Each Compact ps) (n : Nat) (x : Int) :
    eval x (taggedProduct (compact n ps))=eval x (powers n ps) := by
  induction C generalizing n with
  | nil => rfl
  | @cons p ps H T ih =>
    have E := (last_exact p _).mpr H.exact
    cases e : H.degree with
    | zero =>
      rw [e] at E
      have u := constant_unit H e
      have L : compact n (p::ps)=compact (n+1) ps := by rw [compact,E]
      rw [L,ih,powers,u,product_eval,unitPower,Int.one_mul]
    | succ j =>
      rw [e] at E
      have L : compact n (p::ps)=(n,p)::compact (n+1) ps := by rw [compact,E]
      rw [L,taggedProduct,powers,product_eval,product_eval,ih]

theorem compact_coeff {ps : List (List Int)} (C : Each Compact ps) (n : Nat) (k : Nat) :
    coefficients (taggedProduct (compact n ps)) k=coefficients (powers n ps) k :=
  eval_identifies _ _ (fun x=>compact_eval C n x) k

theorem positive_entries {ps : List (List Int)} (C : Each Compact ps) (n : Nat) :
    ∀ r,r∈compact n ps → ∃ k, lastDegree r.2=some (k+1) := by
  induction C generalizing n with
  | nil => intro r h; cases h
  | @cons p ps H T ih =>
    have E := (last_exact p _).mpr H.exact
    cases e : H.degree with
    | zero =>
      rw [e] at E
      have L : compact n (p::ps)=compact (n+1) ps := by rw [compact,E]
      rw [L]
      exact ih (n+1)
    | succ j =>
      rw [e] at E
      have L : compact n (p::ps)=(n,p)::compact (n+1) ps := by rw [compact,E]
      rw [L]
      intro r h
      cases h with
      | head => exact ⟨j,E⟩
      | tail _ h => exact ih (n+1) r h

theorem fixture : compact 1 [[1],[1,1],[1],[0,1]]=[(2,[1,1]),(4,[0,1])] := by rfl

#print axioms constant_unit
#print axioms compact_coeff
#print axioms positive_entries
#print axioms fixture
end CoefficientPole.StockSparseBasis

