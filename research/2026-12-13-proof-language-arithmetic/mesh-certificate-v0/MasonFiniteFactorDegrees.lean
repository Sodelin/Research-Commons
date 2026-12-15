import MasonFinitePacking1245
set_option autoImplicit false
namespace CoefficientPole.FiniteFactorDegrees
open IntegerRowArithmetic (product product_coeff scale scale_coeff)
open IntegerSynthetic (eval)
open IntegerDegree (Bound Degree)
open IntegerVanishing (product_nonzero nonzero_factor)
open IntegerHost (rules)
open PolynomialPowerWronskian (timesPower power)
open ListDegree (coefficients)
open FinitePolynomialPacking (Divides factor_le_budget)

theorem product_degree {p q : List Int} {i j : Nat}
    (hp : Degree (coefficients p) i) (hq : Degree (coefficients q) j) :
    Degree (coefficients (product p q)) (i+j) := by
  have support := CoefficientPole.Degree.support_mul (A:=rules) (p:=coefficients p)
    (q:=coefficients q) hp.1 hq.1
  have read := CoefficientPole.Degree.top_mul (A:=rules) (p:=coefficients p)
    (q:=coefficients q) hp.1 hq.1
  exact ⟨fun k t=>(product_coeff p q k).trans (support k t),fun z=>
    product_nonzero hp.2 hq.2 (((product_coeff p q (i+j)).trans read).symm.trans z)⟩

private theorem degree_one : Degree (coefficients [1]) 0 := by
  constructor
  · intro k h
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rfl
  · intro h; cases h

theorem timesPower_degree (f p : List Int) (i j n : Nat)
    (hf : Degree (coefficients f) i) (hp : Degree (coefficients p) j) :
    Degree (coefficients (timesPower f p n)) (i*n+j) := by
  induction n with
  | zero => exact (Nat.zero_add j).symm ▸ hp
  | succ n ih =>
    have k : i+(i*n+j)=i*(n+1)+j := by
      rw [←Nat.add_assoc,Nat.add_comm i (i*n),Nat.mul_succ]
    exact k ▸ product_degree hf ih

theorem power_degree (f : List Int) (i n : Nat) (hf : Degree (coefficients f) i) :
    Degree (coefficients (power f n)) (i*n) :=
  timesPower_degree f [1] i 0 n hf degree_one

theorem scale_degree (s : Int) (nz : s≠0) (p : List Int) (i : Nat) :
    Degree (coefficients (scale s p)) i ↔ Degree (coefficients p) i := by
  have c (n : Nat) : coefficients (scale s p) n=0 ↔ coefficients p n=0 := by
    have h := (scale_coeff s p n).trans (PairArithmetic.timesComm s (coefficients p n))
    exact ⟨fun z=>(nonzero_factor nz).mp (h.symm.trans z),
      fun z=>h.trans ((nonzero_factor nz).mpr z)⟩
  exact ⟨fun h=>⟨fun n hn=>(c n).mp (h.1 n hn),fun z=>h.2 ((c i).mpr z)⟩,
    fun h=>⟨fun n hn=>(c n).mpr (h.1 n hn),fun z=>h.2 ((c i).mp z)⟩⟩

structure Entry where
  factor : List Int
  degree : Nat
  count : Nat

def materialized : List Entry→List Int
  | [] => [1]
  | e::es => product (power e.factor e.count) (materialized es)

def degreeWeight : List Entry→Nat
  | [] => 0
  | e::es => e.degree*e.count+degreeWeight es

def Valid (rs : List Entry) : Prop := ∀ e,e∈rs → Degree (coefficients e.factor) e.degree

theorem inventory_degree (rs : List Entry) (h : Valid rs) :
    Degree (coefficients (materialized rs)) (degreeWeight rs) := by
  induction rs with
  | nil => exact degree_one
  | cons e es ih =>
    exact product_degree (power_degree e.factor e.degree e.count (h e (List.mem_cons_self ..)))
      (ih (fun k hk=>h k (List.mem_cons_of_mem _ hk)))

theorem scaled_inventory_degree (s : Int) (nz : s≠0) (rs : List Entry) (h : Valid rs) :
    Degree (coefficients (scale s (materialized rs))) (degreeWeight rs) :=
  (scale_degree s nz _ _).mpr (inventory_degree rs h)

theorem weighted_divisor_budget (rs : List Entry) (h : Valid rs) {f : List Int}
    (cert : Divides (materialized rs) f) {d k : Nat}
    (cap : Bound (coefficients f) d) (nz : coefficients f k≠0) : degreeWeight rs≤d :=
  factor_le_budget cert (inventory_degree rs h) cap nz

#print axioms product_degree
#print axioms power_degree
#print axioms scale_degree
#print axioms inventory_degree
#print axioms weighted_divisor_budget
end CoefficientPole.FiniteFactorDegrees

