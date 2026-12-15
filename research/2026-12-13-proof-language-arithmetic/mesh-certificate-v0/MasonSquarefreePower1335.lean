import MasonStockLinearClosure1330
import MasonStockQuotientDegree
set_option autoImplicit false
namespace CoefficientPole.StockSquarefreePower
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (diffList coefficients lastDegree last_exact)
open IntegerDegree (Degree)
open StockPolynomialPacking (Bezout)
open PolynomialPowerWronskian (power dprod_eval)
open StockQuotientDegree (derivativeDegrees)
open IntegerVanishing (product_nonzero)
open FinitePolynomialPacking (eval_identical)
open PairArithmetic SignedOrderCore

private theorem scalar (x z : Int) : eval x [z]=z := by
  change z+x*0=z
  rw [Int.mul_zero,Int.add_zero]

private theorem nxt (x : Int) (f : List Int) (n : Nat) :
    eval x (power f (n+1))=eval x f*eval x (power f n) :=
  product_eval _ _ _

/-- Exact finite coefficient derivative is first established on evaluation;
    evaluator injectivity then reads every coefficient. -/
theorem derivative_eval (x : Int) (f : List Int) (n : Nat) :
    eval x (diffList (power f (n+1)))=
      eval x (power f n)*(Int.ofNat (n+1)*eval x (diffList f)) := by
  induction n with
  | zero =>
    change eval x (diffList (product f [1]))=
      eval x [1]*(1*eval x (diffList f))
    rw [dprod_eval,scalar,Int.one_mul,Int.one_mul]
    change eval x (diffList f)*1+eval x f*0=eval x (diffList f)
    rw [timesComm _ 1,Int.one_mul,Int.mul_zero,Int.add_zero]
  | succ n ih =>
    change eval x (diffList (product f (power f (n+1))))=_
    rw [dprod_eval,ih,nxt]
    let a := eval x f
    let b := eval x (power f n)
    let d := eval x (diffList f)
    let m := Int.ofNat (n+1)
    change d*(a*b)+a*(b*(m*d))=(a*b)*(Int.ofNat (n+1+1)*d)
    rw [timesComm d (a*b),←slide a b,←distribute]
    have e : d+m*d=Int.ofNat (n+1+1)*d := by
      calc
        _ = 1*d+m*d := congrArg (·+m*d) (Int.one_mul d).symm
        _ = (1+m)*d := (distributeLeft _ _ _).symm
        _ = _ := congrArg (·*d) (comm _ _)
    rw [e]

theorem derivative_coeff (f : List Int) (n k : Nat) :
    coefficients (diffList (power f (n+1))) k =
      coefficients (product (power f n) (scale (Int.ofNat (n+1)) (diffList f))) k := by
  apply eval_identifies
  intro x
  rw [product_eval,scale_eval,derivative_eval]

def scale_right {p q : List Int} (s : Int) (nz : s≠0) (h : Bezout p q) :
    Bezout p (scale s q) :=
  ⟨s*h.stock,product_nonzero nz h.live,scale s h.u,h.v,by
    apply eval_identifies
    intro x
    have b := eval_identical _ _ h.exact x
    rw [plus_eval,product_eval,product_eval,scalar] at b
    rw [plus_eval,product_eval,product_eval,scale_eval,scale_eval,scalar,
      switch (eval x p) s,slide s,←distribute,b]⟩

private theorem cancelAdd (a b c : Nat) (h : a+b=a+c) : b=c := by
  induction a with
  | zero =>
    rw [Nat.zero_add,Nat.zero_add] at h
    exact h
  | succ a ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.succ.inj h)

theorem gcd_and_residual (f : List Int) {i : Nat} (df : Degree (coefficients f) i)
    (sq : Bezout f (diffList f)) (n : Nat) :
    lastDegree (IntegerPseudoEuclid.combine (power f (n+1)) (diffList (power f (n+1)))).row=some (i*n) ∧
    lastDegree (ActualStockGcd.derivativeCommon (power f (n+1))).original.q=some i := by
  have full := FiniteFactorDegrees.power_degree f i (n+1) df
  let dr := derivativeDegrees (power f (n+1)) ⟨_,full.2⟩
  let s := Int.ofNat (n+1)
  have nz : s≠0 := fun h=>Nat.noConfusion (Int.ofNat.inj h)
  have eq := StockLinearClosure.computed_degree_from_common
    (p:=power f (n+1)) (q:=diffList (power f (n+1)))
    (fun x=>(nxt x f n).trans (timesComm _ _))
    (fun x=>(derivative_eval x f n).trans (congrArg (eval x (power f n)*·) (scale_eval _ _ _).symm))
    (scale_right s nz sq) (FiniteFactorDegrees.power_degree f i n df) dr.divisorExact
  have split := DerivativeQuotient.degree_split _ full dr.divisorExact dr.quotientExact
  have same : i=dr.quotient := by
    rw [←eq,Nat.mul_succ] at split
    exact cancelAdd (i*n) _ _ split
  exact ⟨((last_exact _ _).mpr dr.divisorExact).trans (congrArg some eq.symm),
    ((last_exact _ _).mpr dr.quotientExact).trans (congrArg some same.symm)⟩

#print axioms derivative_eval
#print axioms derivative_coeff
#print axioms scale_right
#print axioms gcd_and_residual
end CoefficientPole.StockSquarefreePower

