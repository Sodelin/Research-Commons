import MasonOverlapSplit1605
set_option autoImplicit false
namespace CoefficientPole.MasonOverlapWeights
open MasonIndependentRoster (Row)
open MasonOverlapSplit (Raw Split)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (scale product eval_identifies product_eval scale_eval)
open PolynomialPowerWronskian (power)
open ListDegree (coefficients)
open PairArithmetic SignedOrderCore
open IntegerPseudoEuclid (combine)

def overlap (g l r : Row) (e f : Nat) : Row :=
  product (power g (e+f)) (product (power l e) (power r f))

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem plus_pow (x : Int) (i j : Nat) : x^(i+j)=x^i*x^j := by
  induction j with
  | zero => exact ((timesComm _ 1).trans (Int.one_mul _)).symm
  | succ j ih => rw [Nat.add_succ,Int.pow_succ,Int.pow_succ x j,ih,slide]

private theorem mult_pow (a b : Int) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.pow_succ a,Int.pow_succ b,ih,grid]

private theorem eval_pow (p : Row) (n : Nat) (x : Int) : eval x (power p n)=(eval x p)^n := by
  induction n with
  | zero =>
    change 1+x*0=1
    rw [Int.mul_zero,Int.add_zero]
  | succ n ih =>
    change eval x (product p (power p n))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

/-- Arbitrary two existing exponent tags combine U^e V^f into
    common^ (e+f), left-only^e and right-only^f, with their original
    nonzero stock exponents retained. -/
theorem stocked {p q : Row} (T : Raw p q) (e f : Nat) :
    ∀ k,coefficients (scale (T.dl.stock^e*T.dr.stock^f) (product (power p e) (power q f))) k =
      coefficients (overlap (combine p q).row T.dl.q T.dr.q e f) k := by
  apply eval_identifies
  intro x
  have l := FinitePolynomialPacking.eval_identical _ _ T.dl.exact x
  have r := FinitePolynomialPacking.eval_identical _ _ T.dr.exact x
  rw [scale_eval,product_eval] at l r
  rw [scale_eval,product_eval,eval_pow,eval_pow,grid,←mult_pow,←mult_pow,l,r,mult_pow,mult_pow]
  unfold overlap
  rw [product_eval,product_eval,eval_pow,eval_pow,eval_pow,plus_pow,grid]

theorem canonical {p q : Row} (T : Split p q) (e f : Nat) :
    ∀ k,coefficients (product (power p e) (power q f)) k =
      coefficients (overlap T.g T.l T.r e f) k := by
  apply eval_identifies
  intro x
  have l : eval x p=eval x T.g*eval x T.l := (congrArg (eval x) T.exactLeft).trans (product_eval _ _ _)
  have r : eval x q=eval x T.g*eval x T.r := (congrArg (eval x) T.exactRight).trans (product_eval _ _ _)
  rw [product_eval,eval_pow,eval_pow,l,r,mult_pow,mult_pow]
  unfold overlap
  rw [product_eval,product_eval,eval_pow,eval_pow,eval_pow,plus_pow,grid]

#print axioms stocked
#print axioms canonical
end CoefficientPole.MasonOverlapWeights
