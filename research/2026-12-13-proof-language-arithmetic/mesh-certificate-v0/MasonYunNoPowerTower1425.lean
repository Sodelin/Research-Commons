import MasonRosterDegrees1345
set_option autoImplicit false
namespace CoefficientPole.MasonYunNoPowerTower
open IntegerDegree (Degree)
open ListDegree (coefficients)
open PolynomialPowerWronskian (power)
open StockPolynomialPacking (Divides stock_degree_budget)

/-- A single finite power bound suffices: no unending tower of stocked
    divisibility witnesses can be hidden inside a nonzero fixed row. -/
theorem power_cap {D G : List Int} {d g k : Nat}
    (DG : Degree (coefficients D) d) (GG : Degree (coefficients G) g)
    (L : Divides (power D k) G) : d*k≤g :=
  stock_degree_budget L (FiniteFactorDegrees.power_degree D d k DG) GG.1 GG.2

theorem no_next_cut_power {D G : List Int} {d g : Nat}
    (DG : Degree (coefficients D) (d+1)) (GG : Degree (coefficients G) g)
    (L : Divides (power D (g+1)) G) : False := by
  have w := power_cap DG GG L
  have q : g+1≤(d+1)*(g+1) := by
    have e := Nat.mul_le_mul_right (g+1) (Nat.succ_le_succ (Nat.zero_le d))
    rw [Nat.one_mul] at e
    exact e
  exact Nat.not_succ_le_self g (Nat.le_trans q w)

#print axioms power_cap
#print axioms no_next_cut_power
end CoefficientPole.MasonYunNoPowerTower
