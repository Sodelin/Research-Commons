import MasonRawNestedRadicals1435
set_option autoImplicit false
namespace CoefficientPole.MasonWeightedLayers
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockDerivativeStrip (orderedProduct)
open StockPolynomialPacking (Divides)
open PolynomialPowerWronskian (power)
open ListDegree (coefficients)
open IntegerVanishing (product_nonzero)
open SignedOrderCore PairArithmetic

inductive Chain : List Int → List (List Int) → Type where
  | last {q : List Int} : Chain q []
  | more {q r : List Int} {rest : List (List Int)}
      (edge : Divides r q) (tail : Chain r rest) : Chain q (r::rest)

def weighted {q : List Int} {rest : List (List Int)}
    (k : Nat) (S : Chain q rest) : List Int :=
  match S with
  | .last => power q k
  | .more e t => product (power e.q k) (weighted (k+1) t)

def stock {q : List Int} {rest : List (List Int)} (k : Nat) (S : Chain q rest) : Int :=
  match S with
  | .last => 1
  | .more e t => stock (k+1) t * e.stock^k

private theorem unit (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem ep (f : List Int) (k : Nat) (x : Int) : eval x (power f k)=(eval x f)^k := by
  induction k with
  | zero => exact unit x
  | succ k ih =>
    change eval x (product f (power f k))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem mul_pow_stock (a b : Int) (k : Nat) : (a*b)^k=a^k*b^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ,Int.pow_succ a,Int.pow_succ b,ih,grid]

private theorem pow_live {x : Int} (h : x≠0) (k : Nat) : x^k≠0 := by
  induction k with
  | zero => exact (by decide : (1:Int)≠0)
  | succ k ih =>
    rw [Int.pow_succ]
    exact product_nonzero ih h

theorem stock_live {q : List Int} {rest : List (List Int)} (k : Nat) (S : Chain q rest) :
    stock k S≠0 := by
  induction S generalizing k with
  | last => exact (by decide : (1:Int)≠0)
  | more b t ih => exact product_nonzero (ih (k+1)) (pow_live b.live k)

theorem eval_weighted {q : List Int} {rest : List (List Int)} (k : Nat) (S : Chain q rest) (x : Int) :
    stock k S * ((eval x q)^k*eval x (orderedProduct rest)) = eval x (weighted k S) := by
  induction S generalizing k with
  | @last q => 
    change 1*((eval x q)^k*eval x [1])=eval x (power q k)
    rw [unit,Int.one_mul,timesComm _ 1,Int.one_mul,ep]
  | @more q r rest b t ih =>
    change (stock (k+1) t*b.stock^k)*((eval x q)^k*eval x (product r (orderedProduct rest)))=
      eval x (product (power b.q k) (weighted (k+1) t))
    have e := FinitePolynomialPacking.eval_identical _ _ b.exact x
    rw [scale_eval,product_eval] at e
    rw [product_eval,product_eval,ep,←ih (k+1)]
    calc
      _ = (b.stock^k*(eval x q)^k)*(stock (k+1) t*(eval x r*eval x (orderedProduct rest))) := by
        rw [timesComm (stock (k+1) t) (b.stock^k),grid]
      _ = (eval x b.q)^k*(stock (k+1) t*((eval x r)^(k+1)*eval x (orderedProduct rest))) := by
        rw [←mul_pow_stock,e,mul_pow_stock,Int.pow_succ]
        let s := stock (k+1) t
        let a := (eval x b.q)^k
        let c := (eval x r)^k
        let r0 := eval x r
        let v := eval x (orderedProduct rest)
        change (c*a)*(s*(r0*v))=a*(s*((c*r0)*v))
        rw [timesComm c a,slide a c,switch c s,←slide c r0]

theorem coefficient_recombine {q : List Int} {rest : List (List Int)}
    (S : Chain q rest) :
    ∀ i,coefficients (scale (stock 1 S) (orderedProduct (q::rest))) i =
      coefficients (weighted 1 S) i := by
  apply eval_identifies
  intro x
  change eval x (scale (stock 1 S) (product q (orderedProduct rest)))=_
  rw [scale_eval,product_eval]
  have h := eval_weighted 1 S x
  rw [Int.pow_succ] at h
  change stock 1 S * ((1*eval x q)*eval x (orderedProduct rest)) = _ at h
  rw [Int.one_mul] at h
  exact h

#print axioms stock_live
#print axioms eval_weighted
#print axioms coefficient_recombine
end CoefficientPole.MasonWeightedLayers
