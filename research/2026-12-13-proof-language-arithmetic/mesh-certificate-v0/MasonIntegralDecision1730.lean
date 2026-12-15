import MasonExpressionNF1725
set_option autoImplicit false
namespace CoefficientPole.MasonIntegralDecision
open MasonFiniteLattice (Row EqCoeff)
open MasonIntegralBoundary (Integral)
open MasonIntegralGcdTotal (associate trans alias)
open MasonLiveDistributivity (gcd)
open MasonTotalLcmAlgebra (equivalent)
open ListDegree (coefficients)

def zero : Row→Bool
  | [] => true
  | p::ps => if p=0 then zero ps else false

theorem zero_exact (p : Row) : zero p=true ↔ ∀ k,coefficients p k=0 := by
  induction p with
  | nil => exact ⟨fun _ _=>rfl,fun _=>rfl⟩
  | cons p ps ih =>
    by_cases h : p=0
    · rw [zero,if_pos h]
      constructor
      · intro e k
        cases k with
        | zero => exact h
        | succ k => exact ih.mp e k
      · intro e
        exact ih.mpr (fun k=>e (k+1))
    · rw [zero,if_neg h]
      constructor
      · intro e; cases e
      · intro e; exact False.elim (h (e 0))

def coeffEq : Row→Row→Bool
  | [],ys => zero ys
  | xs,[] => zero xs
  | a::xs,b::ys => if a=b then coeffEq xs ys else false

theorem coeff_exact (p q : Row) : coeffEq p q=true ↔ EqCoeff p q := by
  induction p generalizing q with
  | nil =>
    have base : coeffEq [] q=zero q := by cases q <;> rfl
    rw [base]
    exact ⟨fun E k=>((zero_exact q).mp E k).symm,
      fun E=>(zero_exact q).mpr (fun k=>(E k).symm)⟩
  | cons a p ih =>
    cases q with
    | nil => exact zero_exact (a::p)
    | cons b q =>
      by_cases h : a=b
      · rw [coeffEq,if_pos h]
        constructor
        · intro E k
          cases k with
          | zero => exact h
          | succ k => exact (ih q).mp E k
        · intro E
          exact (ih q).mpr (fun k=>E (k+1))
      · rw [coeffEq,if_neg h]
        constructor
        · intro E; cases E
        · intro E; exact False.elim (h (E 0))

/-- Exact Boolean test over literal integer polynomial divisibility.
    Computes the actual total GCD, then ignores trailing-zero spelling. -/
def check (p q : Row) : Bool := coeffEq (gcd p q) (associate p).row

theorem check_exact (p q : Row) : check p q=true ↔ Nonempty (Integral p q) := by
  unfold check
  constructor
  · intro H
    let G := MasonIntegralGcdTotal.compute p q
    exact ⟨trans (associate p).forward (trans (alias ((coeff_exact _ _).mp H)) G.right)⟩
  · intro ⟨H⟩
    let G := MasonIntegralGcdTotal.compute p q
    let U := associate p
    have a : Integral G.row U.row := trans G.left U.forward
    have b : Integral U.row G.row := trans U.backward (G.greatest (alias (fun _=>rfl)) H)
    apply (coeff_exact _ _).mpr
    exact equivalent (MasonTotalGcdAlgebra.normalized p q) (MasonTotalGcdAlgebra.associate_normalized p) a b

theorem fixtures :
    check [2,2] [1,1]=false ∧ check [2,2] [-6,-6,0]=true ∧
    check [0,0] [1]=false ∧ check [0,0] []=true := ⟨rfl,rfl,rfl,rfl⟩

#print axioms zero_exact
#print axioms coeff_exact
#print axioms check_exact
#print axioms fixtures
end CoefficientPole.MasonIntegralDecision
