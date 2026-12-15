import MasonYunDelta1420
import MasonDerivativeConstantsClean1325
set_option autoImplicit false
namespace CoefficientPole.StockYunObstruction
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (diffList)
open StockPolynomialPacking (Bezout Divides)
open FinitePolynomialPacking (eval_identical)
open SignedOrderCore PairArithmetic
open IntegerVanishing (product_nonzero)
open PolynomialPowerWronskian (minusRow)

private theorem minusEval (x : Int) (p q : List Int) :
    eval x (minusRow p q)=eval x p+ -(eval x q) := by
  rw [minusRow,plus_eval,scale_eval,timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul]

/-- Adding a stock-multiple of the fixed left row to the right row
    preserves the scalar Bézout form. -/
def subtractDiv {d h j : List Int} (s t : Int) (ns : s≠0)
    (B : Bezout d h) (D : Divides d j) :
    Bezout d (minusRow (scale s h) (scale t j)) := by
  let X := minusRow (scale s h) (scale t j)
  let V := scale (-t) D.q
  let R := StockSquarefreePower.scale_right (D.stock*s) (product_nonzero D.live ns) B
  let W := StockSquarefree.absorb V R
  have e (x : Int) : eval x (plus (scale (D.stock*s) h) (product d V)) =
      eval x (scale D.stock X) := by
    have q := eval_identical _ _ D.exact x
    rw [scale_eval,product_eval] at q
    change eval x (plus (scale (D.stock*s) h) (product d (scale (-t) D.q)))=
      eval x (scale D.stock (minusRow (scale s h) (scale t j)))
    rw [plus_eval,product_eval,scale_eval,scale_eval,scale_eval,minusEval,
      scale_eval,scale_eval,distribute,slide D.stock,timesNeg,switch D.stock t,
      q,switch (eval x d) (-t),
      timesComm (-t),timesNeg,timesComm _ t]
  let b := StockSquarefree.transport e W
  have k : Divides X (scale D.stock X) :=
    ⟨1,by decide,[D.stock],by
      apply eval_identifies
      intro x
      rw [scale_eval,scale_eval,Int.one_mul,product_eval]
      change D.stock*eval x X=eval x X*(D.stock+x*0)
      rw [Int.mul_zero,Int.add_zero,timesComm]⟩
  exact DerivativeQuotient.inheritBezoutClean (StockEuclideanTransfer.self d) k b

abbrev Delta (p : List Int) :=
  let A := ActualStockGcd.derivativeCommon p
  minusRow (scale A.original.stock A.derived.q) (scale A.derived.stock (diffList A.original.q))

def residue_coprime {d p : List Int} (hp : IntegerPseudoEuclid.Live p)
    (Q : Divides d (ActualStockGcd.derivativeCommon p).original.q)
    (Q' : Divides d (diffList (ActualStockGcd.derivativeCommon p).original.q)) :
    Bezout d (Delta p) :=
  let A := ActualStockGcd.derivativeCommon p
  let B := DerivativeQuotient.inheritBezoutClean Q
    (StockEuclideanTransfer.self A.derived.q) (StockComputedCofactors.derivative_pair p hp)
  subtractDiv A.original.stock A.derived.stock A.original.live B Q'

#print axioms subtractDiv
#print axioms residue_coprime
end CoefficientPole.StockYunObstruction
