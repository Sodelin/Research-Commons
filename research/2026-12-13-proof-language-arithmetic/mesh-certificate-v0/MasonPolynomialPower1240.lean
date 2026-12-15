import MasonCertifiedAllDegrees1235
set_option autoImplicit false
namespace CoefficientPole.PolynomialPowerWronskian
open IntegerSynthetic (eval)
open IntegerCenter (center_head)
open IntegerRowArithmetic GlobalWronskianRow ListDegree
open IntegerHost (rules laws)
open PairArithmetic SignedOrderCore

def timesPower (f p : List Int) : Nat → List Int
  | 0 => p
  | n+1 => product f (timesPower f p n)

def derivativeQuotient (f p : List Int) : Nat → List Int
  | 0 => plus (product (diffList f) p) (product f (diffList p))
  | n+1 => plus (product (diffList f) p) (derivativeQuotient f p n)

def minusRow (p q : List Int) : List Int := plus p (scale (-1) q)

def wronskianQuotient (f p q : List Int) (n : Nat) : List Int :=
  minusRow (product (derivativeQuotient f p n) q) (product (product f p) (diffList q))

private theorem oneRight (x : Int) : x*1=x := (timesComm x 1).trans (Int.one_mul x)

private theorem minus_eval (x : Int) (p q : List Int) :
    eval x (minusRow p q)=eval x p-eval x q := by
  rw [minusRow,plus_eval,scale_eval,Int.sub_eq_add_neg,timesComm (-1),timesNeg,oneRight]

private theorem dprod_coeff (p q : List Int) (k : Nat) :
    coefficients (diffList (product p q)) k=
      coefficients (plus (product (diffList p) q) (product p (diffList q))) k := by
  rw [diff_coeff,plus_coeff,product_coeff,product_coeff]
  have rule := OrdinaryProduct.product_rule laws (coefficients p) (coefficients q) k
  change OrdinaryProduct.derivative rules (mul rules (coefficients p) (coefficients q)) k =
    mul rules (OrdinaryProduct.derivative rules (coefficients p)) (coefficients q) k+
      mul rules (coefficients p) (OrdinaryProduct.derivative rules (coefficients q)) k at rule
  have d : OrdinaryProduct.derivative rules (coefficients (product p q)) k =
      OrdinaryProduct.derivative rules (mul rules (coefficients p) (coefficients q)) k :=
    congrArg (fun t : Int=>Int.ofNat (k+1)*t) (product_coeff p q (k+1))
  have l : mul rules (coefficients (diffList p)) (coefficients q) k =
      mul rules (OrdinaryProduct.derivative rules (coefficients p)) (coefficients q) k :=
    IntegerConvolution.congruence _ _ _ _ (diff_coeff p) (fun _=>rfl) k
  have r : mul rules (coefficients p) (coefficients (diffList q)) k =
      mul rules (coefficients p) (OrdinaryProduct.derivative rules (coefficients q)) k :=
    IntegerConvolution.congruence _ _ _ _ (fun _=>rfl) (diff_coeff q) k
  exact (d.trans rule).trans (by rw [l,r])

private theorem coeff_eval (p q : List Int) (h : ∀ k,coefficients p k=coefficients q k) (x : Int) :
    eval x p=eval x q := by
  have z := CenteredTruncation.center_congruence x p q h 0
  exact (center_head x p).symm.trans (z.trans (center_head x q))

theorem dprod_eval (x : Int) (p q : List Int) :
    eval x (diffList (product p q))=eval x (diffList p)*eval x q+eval x p*eval x (diffList q) := by
  exact (coeff_eval _ _ (dprod_coeff p q) x).trans (by rw [plus_eval,product_eval,product_eval])

theorem timesPower_eval (x : Int) (f p : List Int) (n : Nat) :
    eval x (timesPower f p n)=(eval x f)^n*eval x p := by
  induction n with
  | zero => exact (Int.one_mul _).symm
  | succ n ih =>
    rw [timesPower,product_eval,ih,Int.pow_succ]
    exact (switch _ _ _).trans (slide _ _ _).symm

theorem derivative_power_eval (x : Int) (f p : List Int) (n : Nat) :
    eval x (diffList (timesPower f p (n+1)))=(eval x f)^n*eval x (derivativeQuotient f p n) := by
  induction n with
  | zero =>
    change eval x (diffList (product f p))=1*eval x (plus (product (diffList f) p) (product f (diffList p)))
    rw [Int.one_mul,plus_eval,product_eval,product_eval,dprod_eval]
  | succ n ih =>
    change eval x (diffList (product f (timesPower f p (n+1))))=
      (eval x f)^(n+1)*eval x (plus (product (diffList f) p) (derivativeQuotient f p n))
    rw [dprod_eval,ih,timesPower_eval,plus_eval,product_eval,distribute]
    have W : eval x (diffList f)*((eval x f)^(n+1)*eval x p) =
        (eval x f)^(n+1)*(eval x (diffList f)*eval x p) := switch _ _ _
    have Y : eval x f*((eval x f)^n*eval x (derivativeQuotient f p n)) =
        (eval x f)^(n+1)*eval x (derivativeQuotient f p n) := by
      rw [←slide,Int.pow_succ,timesComm (eval x f) ((eval x f)^n)]
    rw [W,Y]

theorem wronskian_power_eval (x : Int) (f p q : List Int) (n : Nat) :
    eval x (row (timesPower f p (n+1)) q) =
      eval x (timesPower f (wronskianQuotient f p q n) n) := by
  change eval x (minusRow (product (diffList (timesPower f p (n+1))) q)
    (product (timesPower f p (n+1)) (diffList q)))=_
  rw [minus_eval,product_eval,product_eval,derivative_power_eval,timesPower_eval x f p,
    timesPower_eval,wronskianQuotient,minus_eval,product_eval,product_eval,product_eval,
    Int.pow_succ,slide,slide]
  have fact (a b c : Int) : a*(b-c)=a*b-a*c := by
    rw [timesComm a (b-c),subTimes,timesComm b a,timesComm c a]
  rw [fact,slide,slide]

theorem wronskian_power_factor (f p q : List Int) (n k : Nat) :
    coefficients (row (timesPower f p (n+1)) q) k =
    coefficients (timesPower f (wronskianQuotient f p q n) n) k :=
  eval_identifies _ _ (fun x=>wronskian_power_eval x f p q n) k

def power (f : List Int) (n : Nat) : List Int := timesPower f [1] n

theorem actual_power (f p : List Int) (n k : Nat) :
    coefficients (timesPower f p n) k=mul rules (coefficients (power f n)) (coefficients p) k := by
  have e (x : Int) : eval x (timesPower f p n)=eval x (product (power f n) p) := by
    rw [product_eval,power,timesPower_eval x f p,timesPower_eval x f [1]]
    have one : eval x [1]=1 := by
      change 1+x*0=1
      rw [Int.mul_zero,Int.add_zero]
    rw [one,oneRight]
  exact (eval_identifies _ _ e k).trans (product_coeff _ _ _)

def powerDivisor (f p q : List Int) (n : Nat) :
    PolynomialPacking.Divisor rules (coefficients (power f n))
      (coefficients (row (timesPower f p (n+1)) q)) :=
  ⟨coefficients (wronskianQuotient f p q n),
    fun k=>(wronskian_power_factor f p q n k).trans (actual_power f _ n k)⟩

theorem nonlinear_fixture :
    ∀ k, coefficients (row (timesPower [1,0,1] [1] 2) [1]) k =
      mul rules (coefficients [1,0,1]) (coefficients [0,4]) k := by
  intro k
  have h := (powerDivisor [1,0,1] [1] [1] 1).exact k
  change coefficients (row (timesPower [1,0,1] [1] 2) [1]) k =
    mul rules (coefficients (power [1,0,1] 1))
      (coefficients (wronskianQuotient [1,0,1] [1] [1] 1)) k at h
  have P (i : Nat) : coefficients (power [1,0,1] 1) i=coefficients [1,0,1] i := by
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i => cases i <;> rfl
  have Q (i : Nat) : coefficients (wronskianQuotient [1,0,1] [1] [1] 1) i=coefficients [0,4] i := by
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i => cases i <;> rfl
  exact h.trans (IntegerConvolution.congruence _ _ _ _ P Q k)

#print axioms nonlinear_fixture
#print axioms actual_power
#print axioms powerDivisor
#print axioms dprod_eval
#print axioms timesPower_eval
#print axioms derivative_power_eval
#print axioms wronskian_power_eval
#print axioms wronskian_power_factor
end CoefficientPole.PolynomialPowerWronskian
