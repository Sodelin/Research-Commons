import MasonGlobalWronskianTransport1220
import MasonWronskianCap1145
import IntegerEvaluationWitness1215
set_option autoImplicit false
namespace CoefficientPole.GlobalWronskianBudget
open IntegerSynthetic IntegerCenter IntegerEvaluationWitness
open IntegerHost (rules)
open IntegerVanishing (ExactOrder)
open ListDegree (coefficients lastDegree last_exact last_spec)
open GlobalWronskianRow
open GlobalWronskianTransport (exact_global_order)
open CenteredInventory
open CenteredWronskian (wronskian_zero)

theorem cap_row {p q : List Int} {i j : Nat}
    (P : IntegerDegree.Bound (coefficients p) (i+1))
    (Q : IntegerDegree.Bound (coefficients q) (j+1)) :
    IntegerDegree.Bound (coefficients (row p q)) (i+j+1) := by
  intro k h
  exact (coefficient p q k).trans ((wronskian_zero _ _ _).mpr (MasonWronskian.global_cap (A:=rules) (p:=coefficients p) (q:=coefficients q) P Q k h))

theorem cap_equal_row {p q : List Int} {i : Nat}
    (P : IntegerDegree.Bound (coefficients p) (i+1))
    (Q : IntegerDegree.Bound (coefficients q) (i+1)) :
    IntegerDegree.Bound (coefficients (row p q)) (i+i) := by
  intro k h
  exact (coefficient p q k).trans ((wronskian_zero _ _ _).mpr (MasonWronskian.equal_degree_cap (A:=rules) (p:=coefficients p) (q:=coefficients q) P Q k h))

theorem live_coefficient (p : List Int) (s : Int × Nat)
    (live : centered s.1 p s.2 ≠ 0) : ∃ k, coefficients p k ≠ 0 := by
  cases eq : lastDegree p with
  | none =>
    have z := last_spec p
    rw [eq] at z
    have h := CenteredTruncation.center_congruence s.1 p [] z s.2
    exact False.elim (live h)
  | some k => exact ⟨k,((last_exact p k).mp eq).2⟩

/-- All the local receipts debit a single global Wronskian. Its nonzero
    coefficient is derived from one actual local certificate. -/
theorem budget (p q : List Int) (rs : List RootSpec) (d : Nat)
    (cap : IntegerDegree.Bound (coefficients (row p q)) d)
    (distinct : rs.Pairwise (fun a b=>a.1≠b.1))
    (test : ∀ s,s∈rs → Vanish rules (centered s.1 (row p q)) s.2)
    (s : Int) (n : Nat) (live : centered s (row p q) n ≠ 0) :
    weight rs≤d := by
  obtain ⟨k,hk⟩ := live_coefficient (row p q) (s,n) live
  exact degree_from_nonzero_coefficient rs _ d cap distinct test hk

theorem product_row_bound (q t : List Int) {i j : Nat}
    (Q : IntegerDegree.Bound (coefficients q) i)
    (T : IntegerDegree.Bound (coefficients t) j) :
    IntegerDegree.Bound (coefficients (IntegerRowArithmetic.product q t)) (i+j) := by
  intro k h
  exact (IntegerRowArithmetic.product_coeff q t k).trans (Degree.support_mul (A:=rules) (p:=coefficients q) (q:=coefficients t) Q T k h)

theorem isolated_inventory_budget (p q t : List Int) (rs : List RootSpec) (d : Nat)
    (cap : IntegerDegree.Bound (coefficients (row p (IntegerRowArithmetic.product q t))) d)
    (distinct : rs.Pairwise (fun a b=>a.1≠b.1))
    (h : ∀ z,z∈rs → ExactOrder (centered z.1 p) (z.2+1) ∧ eval z.1 q≠0 ∧ eval z.1 t≠0)
    {s : RootSpec} (site : s∈rs) :
    weight rs≤d := by
  have localOrder (u : RootSpec) (e : u∈rs) :=
    exact_global_order u.1 p q t u.2 (h u e).1 (h u e).2.1 (h u e).2.2
  exact budget p _ rs d cap distinct (fun u e=>(localOrder u e).1) s.1 s.2 (localOrder s site).2

#print axioms cap_row
#print axioms cap_equal_row
#print axioms live_coefficient
#print axioms budget
#print axioms product_row_bound
#print axioms isolated_inventory_budget
end CoefficientPole.GlobalWronskianBudget
