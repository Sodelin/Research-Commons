import MasonStockQuotientDegree
import MasonGcdAlias1325
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CoefficientPole.ActualStockScale
open IntegerPseudoEuclid (Live combine)
open ListDegree (coefficients diffList diff_coeff last_exact lastDegree)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (scale scale_coeff product_eval scale_eval eval_identifies)
open StockPolynomialPacking (Divides stock_degree_budget)
open StockQuotientDegree (derivativeDegrees stock_live_factors)
open ActualStockGcd (common_receipts greatest_receipt derivativeCommon)
open IntegerVanishing (product_nonzero)
open PairArithmetic SignedOrderCore

abbrev Scaled (s : Int) (p q : List Int) := ∀ k, coefficients q k = s*coefficients p k

private theorem normalize {s : Int} {p q : List Int} (e : Scaled s p q) (x : Int) :
    eval x q = s*eval x p :=
  (FinitePolynomialPacking.eval_identical _ _ (fun k=>(e k).trans (scale_coeff s p k).symm) x).trans
    (scale_eval x s p)

def scaleForward {g p q : List Int} {s : Int} (e : Scaled s p q) (d : Divides g p) :
    Divides g q where
  stock := d.stock
  live := d.live
  q := scale s d.q
  exact := by
    apply eval_identifies
    intro x
    have h := FinitePolynomialPacking.eval_identical _ _ d.exact x
    rw [scale_eval,product_eval] at h
    rw [scale_eval,product_eval,scale_eval,normalize e,switch d.stock s,h,switch s]

def scaleBackward {g p q : List Int} {s : Int} (nz : s≠0) (e : Scaled s p q) (d : Divides g q) :
    Divides g p where
  stock := d.stock*s
  live := product_nonzero d.live nz
  q := d.q
  exact := by
    apply eval_identifies
    intro x
    have h := FinitePolynomialPacking.eval_identical _ _ d.exact x
    rw [scale_eval,product_eval] at h
    rw [scale_eval,product_eval,slide,←normalize e]
    exact h

theorem diff_scaled {p q : List Int} {s : Int} (e : Scaled s p q) :
    Scaled s (diffList p) (diffList q) := by
  intro k
  rw [diff_coeff,diff_coeff]
  change Int.ofNat (k+1)*coefficients q (k+1) = s*(Int.ofNat (k+1)*coefficients p (k+1))
  rw [e,switch]

theorem gcd_scaled {p q p' q' : List Int} {s t : Int} (ns : s≠0) (nt : t≠0)
    (a : Scaled s p p') (b : Scaled t q q') (hp : Live p) :
    lastDegree (combine p q).row = lastDegree (combine p' q').row := by
  let l := combine p q
  let r := combine p' q'
  have lP := (common_receipts p q).1
  have lQ := (common_receipts p q).2
  have rP := (common_receipts p' q').1
  have rQ := (common_receipts p' q').2
  have lr : Divides l.row r.row := greatest_receipt (scaleForward a lP) (scaleForward b lQ)
  have rl : Divides r.row l.row := greatest_receipt (scaleBackward ns a rP) (scaleBackward nt b rQ)
  have hpl : Live p' := by
    obtain ⟨k,nz⟩ := hp
    exact ⟨k,fun z=>product_nonzero ns nz ((a k).symm.trans z)⟩
  cases e : lastDegree l.row with
  | none => exact False.elim ((stock_live_factors lP hp).1 e)
  | some i =>
    cases f : lastDegree r.row with
    | none => exact False.elim ((stock_live_factors rP hpl).1 f)
    | some j =>
      have hi := (last_exact l.row i).mp e
      have hj := (last_exact r.row j).mp f
      exact congrArg some (Nat.le_antisymm
        (stock_degree_budget lr hi hj.1 hj.2) (stock_degree_budget rl hj hi.1 hi.2))

theorem quotient_scaled {p q : List Int} {s : Int} (nz : s≠0) (e : Scaled s p q)
    (hp : Live p) (hq : Live q) :
    StockQuotientDegree.readings (derivativeDegrees p hp) =
      StockQuotientDegree.readings (derivativeDegrees q hq) := by
  let P := derivativeDegrees p hp
  let Q := derivativeDegrees q hq
  have d : IntegerDegree.Degree (coefficients q) P.source :=
    ⟨fun k h=>(e k).trans ((congrArg (fun a=>s*a) (P.sourceExact.1 k h)).trans (Int.mul_zero _)),
      fun h=>product_nonzero nz P.sourceExact.2 ((e P.source).symm.trans h)⟩
  have es := Option.some.inj (((last_exact q P.source).mpr d).symm.trans
    ((last_exact q Q.source).mpr Q.sourceExact))
  have pg := (last_exact _ P.divisor).mpr P.divisorExact
  have qg := (last_exact _ Q.divisor).mpr Q.divisorExact
  have eg := Option.some.inj (pg.symm.trans ((gcd_scaled nz nz e (diff_scaled e) hp).trans qg))
  have er := (StockQuotientDegree.quotient_sub _ P).trans
    ((congrArg (fun a=>a-P.divisor) es).trans
     ((congrArg (fun b=>Q.source-b) eg).trans (StockQuotientDegree.quotient_sub _ Q).symm))
  change (P.source,P.divisor,P.quotient) = (Q.source,Q.divisor,Q.quotient)
  rw [es,eg,er]

theorem nonlinear_cube :
    StockQuotientDegree.readings (derivativeDegrees [1,0,3,0,3,0,1] ⟨6,by decide⟩) = (6,4,2) ∧
    StockQuotientDegree.readings (derivativeDegrees [-2,0,-6,0,-6,0,-2,0] ⟨6,by decide⟩) = (6,4,2) := by decide

#print axioms scaleForward
#print axioms scaleBackward
#print axioms diff_scaled
#print axioms gcd_scaled
#print axioms quotient_scaled
#print axioms nonlinear_cube
end CoefficientPole.ActualStockScale
