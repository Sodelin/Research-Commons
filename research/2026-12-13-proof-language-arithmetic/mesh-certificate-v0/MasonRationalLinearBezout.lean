import MasonStockPacking1250
import MasonRationalSynthetic
set_option autoImplicit false
namespace CoefficientPole.RationalLinearBezout
open RationalSynthetic (factorRow factor_eval)
open StockPolynomialPacking (Bezout)
open FinitePolynomialPacking (eval_identical)
open IntegerSynthetic (eval)
open IntegerVanishing (product_nonzero)
open IntegerRowArithmetic (plus product scale plus_eval product_eval scale_eval eval_identifies)
open PolynomialPowerWronskian (power)
open PairArithmetic (timesComm comm asc inverse shuffle distribute distributeLeft)
open SignedOrderCore (slide timesNeg switch subTimes)
open ListDegree (coefficients)

def determinant (d₁ n₁ d₂ n₂ : Int) := n₁*d₂-n₂*d₁

private theorem det_live {d₁ n₁ d₂ n₂ : Int} (sep : n₁*d₂≠n₂*d₁) :
    determinant d₁ n₁ d₂ n₂≠0 := by
  intro h
  apply sep
  have e := congrArg (fun z=>z+n₂*d₁) h
  change (n₁*d₂-n₂*d₁)+n₂*d₁=0+n₂*d₁ at e
  rw [Int.sub_eq_add_neg,asc,comm (-(n₂*d₁)),inverse,Int.add_zero,comm 0,Int.add_zero] at e
  exact e

private theorem const_eval (a x : Int) : eval x [a]=a := by
  change a+x*0=a
  rw [Int.mul_zero,Int.add_zero]

private theorem det_eval (d₁ n₁ d₂ n₂ x : Int) :
    (d₁*x-n₁)*(-d₂)+(d₂*x-n₂)*d₁=determinant d₁ n₁ d₂ n₂ := by
  let k := d₁*(d₂*x)
  have u : (d₁*x-n₁)*(-d₂)= -k+n₁*d₂ := by
    unfold k
    rw [subTimes,timesNeg,timesNeg,Int.sub_eq_add_neg,Int.neg_neg,slide,timesComm x d₂]
  have v : (d₂*x-n₂)*d₁=k-n₂*d₁ := by
    unfold k
    rw [subTimes,timesComm (d₂*x) d₁]
  rw [u,v,determinant,Int.sub_eq_add_neg,Int.sub_eq_add_neg,shuffle,comm (-k),inverse,
    comm 0,Int.add_zero]

def rationalLinear (d₁ n₁ d₂ n₂ : Int) (sep : n₁*d₂≠n₂*d₁) :
    Bezout (factorRow d₁ n₁) (factorRow d₂ n₂) where
  stock := determinant d₁ n₁ d₂ n₂
  live := det_live sep
  u := [-d₂]
  v := [d₁]
  exact := by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval,factor_eval,factor_eval,const_eval,const_eval,const_eval]
    exact det_eval d₁ n₁ d₂ n₂ x

private theorem bez_eval {p q : List Int} (b : Bezout p q) (x : Int) :
    eval x p*eval x b.u+eval x q*eval x b.v=b.stock := by
  have h := eval_identical _ _ b.exact x
  rw [plus_eval,product_eval,product_eval,const_eval] at h
  exact h

def swap {p q : List Int} (b : Bezout p q) : Bezout q p where
  stock := b.stock
  live := b.live
  u := b.v
  v := b.u
  exact := by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval,const_eval,comm]
    exact bez_eval b x

private theorem mul_shuffle (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

def product_left {p q r : List Int} (b : Bezout p r) (c : Bezout q r) :
    Bezout (product p q) r where
  stock := b.stock*c.stock
  live := product_nonzero b.live c.live
  u := product b.u c.u
  v := plus (product (product p b.u) c.v) (scale c.stock b.v)
  exact := by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval,product_eval,product_eval,const_eval,
      plus_eval,product_eval,product_eval,scale_eval]
    let P := eval x p
    let Q := eval x q
    let R := eval x r
    let U := eval x b.u
    let V := eval x b.v
    let X := eval x c.u
    let Y := eval x c.v
    change (P*Q)*(U*X)+R*((P*U)*Y+c.stock*V)=b.stock*c.stock
    have left : R*((P*U)*Y)=(P*U)*(R*Y) := switch _ _ _
    have right : R*(c.stock*V)=(R*V)*c.stock :=
      (switch R c.stock V).trans (timesComm c.stock (R*V))
    rw [mul_shuffle P Q U X,distribute,left,right,←asc,←distribute,bez_eval c x,←distributeLeft,bez_eval b x]

private def unitLeft (q : List Int) : Bezout [1] q where
  stock := 1
  live := by intro h; cases h
  u := [1]
  v := []
  exact := by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval,const_eval]
    change (1:Int)*1+eval x q*0=1
    rw [Int.mul_zero,Int.add_zero,Int.one_mul]

def power_left {p q : List Int} (b : Bezout p q) : (n : Nat)→Bezout (power p n) q
  | 0 => unitLeft q
  | n+1 => product_left b (power_left b n)

def rationalPowers (d₁ n₁ d₂ n₂ : Int) (sep : n₁*d₂≠n₂*d₁) (m n : Nat) :
    Bezout (power (factorRow d₁ n₁) m) (power (factorRow d₂ n₂) n) :=
  swap (power_left (swap (power_left (rationalLinear d₁ n₁ d₂ n₂ sep) m)) n)

#print axioms rationalLinear
#print axioms product_left
#print axioms power_left
#print axioms rationalPowers
end CoefficientPole.RationalLinearBezout

