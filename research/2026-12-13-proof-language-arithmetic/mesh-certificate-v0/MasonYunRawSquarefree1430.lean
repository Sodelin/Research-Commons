import MasonRosterSquarefree1415
import MasonStripDegreeBudget1400
import MasonYunClose1430
import MasonYunPowerTransport1430
import MasonYunPower1430
set_option autoImplicit false
namespace CoefficientPole.MasonYunRawSquarefree

/-- The actual integer-stock quotient of a live raw row by its computed
derivative gcd is squarefree. No factor roster or per-factor certificates. -/
theorem actual (p : List Int) (hp : IntegerPseudoEuclid.Live p) :
    StockSquarefree.Squarefree (ActualStockGcd.derivativeCommon p).original.q :=
  MasonYunClose.squarefree_of_power_parts p hp
    (fun n q qd g => StockYunPower.raise_derivative n q qd g)
    (fun k b d => MasonYunPowerTransport.close p k b d)

open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockPolynomialPacking (Divides)
open StockDerivativeStrip (Trace next removedRows)
open ListDegree (coefficients)
open IntegerDegree (Degree)
open SignedOrderCore PairArithmetic

def receipt_proportional {G p : List Int} {g : Nat}
    (d : Degree (coefficients G) g) (a b : Divides G p) :
    MasonStripScale.Rel a.q b.q := by
  refine ⟨b.stock,a.stock,b.live,a.live,fun k=>?_⟩
  have H := StockScalarProportionality.cancel_product d
    (a:=scale b.stock a.q) (b:=scale a.stock b.q) (fun x=>by
      rw [scale_eval,scale_eval,←slide,←slide,
        timesComm (eval x G) b.stock,timesComm (eval x G) a.stock,slide,slide]
      have A := FinitePolynomialPacking.eval_identical _ _ a.exact x
      have B := FinitePolynomialPacking.eval_identical _ _ b.exact x
      rw [scale_eval,product_eval] at A B
      rw [←A,←B,switch b.stock]) k
  exact (scale_coeff _ _ _).symm.trans (H.trans (scale_coeff _ _ _))

theorem every_emitted {p z : List Int} {n h : Nat} (T : Trace p n z h) :
    ∀ q, q∈removedRows T → StockSquarefree.Squarefree q := by
  induction T with
  | stop _ =>
    intro q e
    cases e
  | @hop p z n k h D C l V ih =>
    intro q e
    cases e with
    | head =>
      have stock := receipt_proportional (MasonStripDegreeBudget.current V) C.original
        (ActualStockGcd.derivativeCommon p).original
      exact StockRosterSquarefree.squarefree_rel stock (actual p ⟨_,D.2⟩)
    | tail _ e => exact ih q e

#print axioms actual
#print axioms receipt_proportional
#print axioms every_emitted
end CoefficientPole.MasonYunRawSquarefree
