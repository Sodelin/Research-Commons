import MasonIntegerCoefficients
import OrdinaryWronskianBridge1140
set_option autoImplicit false
namespace CoefficientPole.IntegerHost
open MasonWronskian
open SignedOrderCore PairArithmetic

private theorem pos_or_neg {a : Int} (h : a≠0) : 0<a ∨ a<0 := by
  by_cases p : 0<a
  · exact .inl p
  · apply Or.inr
    by_cases q : a<0
    · exact q
    · exact False.elim (h (anti (order p) (order q)))

private theorem nonzero_product {a b : Int} (a0 : a≠0) (b0 : b≠0) : a*b≠0 := by
  intro e
  have cannot {t : Int} (tp : 0<t) (q : t*b=0) : False := by
    obtain ⟨m,R⟩ := oneRep tp
    have z : rules.eq (rules.wt (m+1) b) (rules.wt 0 b) := by
      change Int.ofNat (m+1)*b=0*b
      rw [←R,q,zeroTimes]
    exact Nat.noConfusion (rules.faithful b0 z)
  cases pos_or_neg a0 with
  | inl p => exact cannot p e
  | inr q =>
    have t := (gap a 0).mp q
    rw [Int.sub_eq_add_neg,comm 0,Int.add_zero] at t
    apply cannot t
    rw [timesComm (-a) b,timesNeg,timesComm b a,e,Int.neg_zero]

/-- In the concrete integer coefficient host the leading-product premise
    follows from the two nonzero coefficient observations. -/
theorem isolated_integer_root {p q : Series Int} {n : Nat}
    (P : Vanish rules p (n+1)) (a : p (n+1)≠0) (b : q 0≠0) :
    (∀ k, k<n → OrdinaryBalanced rules p q k) ∧ ¬OrdinaryBalanced rules p q n :=
  isolated_root laws P (nonzero_product a b)

#print axioms pos_or_neg
#print axioms nonzero_product
#print axioms isolated_integer_root
end CoefficientPole.IntegerHost
