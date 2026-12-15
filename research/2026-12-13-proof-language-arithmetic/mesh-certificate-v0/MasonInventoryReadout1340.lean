import MasonPowerInventory1340
import MasonStockQuotientDegree
set_option autoImplicit false
namespace CoefficientPole.MasonInventoryReadout
open StockPowerInventory (Roster Evidence certify)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (eval_identifies product_eval)
open IntegerDegree (Degree)
open ListDegree (coefficients diffList lastDegree last_exact)
open StockPolynomialPacking (Bezout)

private theorem cancel (a b c : Nat) (h : a+b=a+c) : b=c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem readout {p g r h : List Int} {i j : Nat} (T : Roster p g r h)
    (dg : Degree (coefficients g) i) (dr : Degree (coefficients r) j) :
    lastDegree (IntegerPseudoEuclid.combine p (diffList p)).row = some i ∧
    lastDegree (ActualStockGcd.derivativeCommon p).original.q = some j := by
  let W := certify T
  have eq := eval_identifies (p:=p) (q:=IntegerRowArithmetic.product g r)
    (fun x => (W.original x).trans (product_eval x g r).symm)
  have exactProd := FinitePolynomialPacking.product_degree dg dr
  have exactP : Degree (coefficients p) (i+j) :=
    ⟨fun k hk => (eq k).trans (exactProd.1 k hk),fun e => exactProd.2 ((eq _).symm.trans e)⟩
  let S := StockQuotientDegree.derivativeDegrees p ⟨i+j,exactP.2⟩
  have gd := StockLinearClosure.computed_degree_from_common W.original W.derivative W.coprime dg S.divisorExact
  have dp := DerivativeQuotient.degree_split _ exactP (gd.symm ▸ S.divisorExact) S.quotientExact
  have qr : j=S.quotient := cancel i j S.quotient dp
  exact ⟨(last_exact _ _).mpr (gd.symm ▸ S.divisorExact),
    (last_exact _ _).mpr (qr.symm ▸ S.quotientExact)⟩

def radicalSquarefree : {p g r h : List Int} → Roster p g r h → Bezout r (diffList r)
  | _,_,_,_,.nil => StockPowerInventory.base.coprime
  | _,_,_,_,.cons f _ F cross tail =>
    StockSquarefree.productWitness F (radicalSquarefree tail) cross

#print axioms readout
#print axioms radicalSquarefree
end CoefficientPole.MasonInventoryReadout
