import MasonFactorProductBridge1335
import MasonSquarefreePower1335
set_option autoImplicit false
namespace CoefficientPole.MasonTwoPowers
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product scale product_eval scale_eval)
open IntegerDegree (Degree)
open ListDegree (coefficients diffList lastDegree last_exact)
open StockPolynomialPacking (Bezout)
open PolynomialPowerWronskian (power)
open StockSquarefreePower (derivative_eval scale_right)

theorem reduced_two_powers (f g : List Int) {i j : Nat} (df : Degree (coefficients f) i)
    (dg : Degree (coefficients g) j) (sf : Bezout f (diffList f))
    (sg : Bezout g (diffList g)) (cross : Bezout f g) (m n : Nat) :
    let P := product (power f (m+1)) (power g (n+1))
    lastDegree (ActualStockGcd.derivativeCommon P).original.q = some (i+j) := by
  apply (last_exact _ _).mpr
  have nz (k : Nat) : (Int.ofNat (k+1))≠0 :=
    fun h=>Nat.noConfusion (Int.ofNat.inj h)
  exact MasonFactorProductBridge.product_reduced_degree
    (fun x=>(product_eval x f (power f m)).trans (PairArithmetic.timesComm _ _))
    (fun x=>(product_eval x g (power g n)).trans (PairArithmetic.timesComm _ _))
    (fun x=>(derivative_eval x f m).trans
      (congrArg (eval x (power f m)*·) (scale_eval _ _ _).symm))
    (fun x=>(derivative_eval x g n).trans
      (congrArg (eval x (power g n)*·) (scale_eval _ _ _).symm))
    (scale_right _ (nz m) sf) (scale_right _ (nz n) sg) cross
    (FiniteFactorDegrees.power_degree f i m df)
    (FiniteFactorDegrees.power_degree g j n dg) df dg

#print axioms reduced_two_powers
end CoefficientPole.MasonTwoPowers
