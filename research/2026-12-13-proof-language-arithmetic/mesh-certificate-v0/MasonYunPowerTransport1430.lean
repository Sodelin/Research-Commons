import MasonYunCongruence1425
import MasonYunObstruction1425
set_option autoImplicit false
namespace CoefficientPole.MasonYunPowerTransport
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (diffList)
open StockPolynomialPacking (Divides Bezout)
open PolynomialPowerWronskian (power minusRow)
open StockYunObstruction (Delta)
open MasonYunCongruence (G Q extendLeft)
open SignedOrderCore PairArithmetic

def coprime_power {D : List Int} (p : List Int) (k : Nat) (B : Bezout D (Delta p)) :
    Bezout (power D k) (Delta p) :=
  RationalLinearBezout.power_left B k

/-- Cancel a factor which has a nonzero stocked Bézout line with the
    claimed divisor. All remaining integer scales are part of the receipt. -/
def strip_right {D G R : List Int} (B : Bezout D R)
    (H : Divides D (product G R)) : Divides D G :=
  StockLinearClosure.commonGreatest
    (fun x=>product_eval x G D) (fun x=>product_eval x G R) B
    (extendLeft (StockEuclideanTransfer.self D) G) H

private theorem minus_eval (x : Int) (a b : List Int) :
    eval x (minusRow a b) = eval x a-eval x b := by
  rw [minusRow,plus_eval,scale_eval,timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul,Int.sub_eq_add_neg]

theorem delta_factor (p : List Int) (x : Int) :
    eval x (product (G p) (Delta p)) =
      eval x (scale (ActualStockGcd.derivativeCommon p).derived.stock
        (product (diffList (G p)) (Q p))) := by
  rw [product_eval,scale_eval,product_eval]
  unfold Delta
  rw [minus_eval,scale_eval,scale_eval]
  exact StockYunDelta.delta p x

def to_delta_product {D : List Int} (p : List Int)
    (H : Divides D (product (diffList (G p)) (Q p))) :
    Divides D (product (G p) (Delta p)) :=
  let A := ActualStockGcd.derivativeCommon p
  let d := ActualStockScale.scaleForward (scale_coeff A.derived.stock _ ) H
  ActualStockGcdAlias.moveSource
    (eval_identifies _ _ fun x=>(delta_factor p x).symm) d

/-- The factor-growing half of the raw Yun step. Once D^k divides G'Q
    and D is relatively prime to Delta, D^k divides G itself. -/
def close {D : List Int} (p : List Int) (k : Nat) (B : Bezout D (Delta p))
    (H : Divides (power D k) (product (diffList (G p)) (Q p))) :
    Divides (power D k) (G p) :=
  strip_right (coprime_power p k B) (to_delta_product p H)

#print axioms coprime_power
#print axioms strip_right
#print axioms delta_factor
#print axioms to_delta_product
#print axioms close
end CoefficientPole.MasonYunPowerTransport
