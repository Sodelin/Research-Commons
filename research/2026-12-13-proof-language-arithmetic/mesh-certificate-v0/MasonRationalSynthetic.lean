import MasonCenterAlgebra1220
import MasonUnitOrder
set_option autoImplicit false
namespace CoefficientPole.RationalSynthetic
open IntegerSynthetic (eval divide factor_exact)
open IntegerRowArithmetic (scale product scale_eval product_eval eval_identifies)
open IntegerVanishing (product_nonzero)
open PairArithmetic (timesComm distribute)
open SignedOrderCore (slide switch)
open ListDegree (coefficients)

def clear (d : Int) : List Int→Int×List Int
  | [] => (1,[])
  | a::p => let t := clear d p; (d*t.1,(t.1*a)::t.2)

def CrossRoot (d n : Int) (p : List Int) : Prop := eval n (clear d p).2=0

def rootCheck (d n : Int) (p : List Int) : Bool := decide (eval n (clear d p).2=0)

theorem check_exact (d n : Int) (p : List Int) : rootCheck d n p=true ↔ CrossRoot d n p :=
  Iff.intro (fun h=>(@of_decide_eq_true (eval n (clear d p).2=0) _ h))
    (fun h=>@decide_eq_true (eval n (clear d p).2=0) _ h)

theorem clear_positive_slots (d : Int) (p : List Int) : (clear d p).2.length=p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => exact congrArg Nat.succ ih

theorem stock_live (d : Int) (p : List Int) (nz : d≠0) : (clear d p).1≠0 := by
  induction p with
  | nil => intro h; cases h
  | cons a p ih => exact product_nonzero nz ih

private theorem pair_mul (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [←slide (a*b) c d,slide a b c,timesComm b c,←slide a c b,slide (a*c) b d]

theorem clear_eval (d x : Int) (p : List Int) :
    d*eval (d*x) (clear d p).2=(clear d p).1*eval x p := by
  induction p with
  | nil =>
    change d*0=(1:Int)*0
    rw [Int.mul_zero,Int.mul_zero]
  | cons a p ih =>
    let k := (clear d p).1
    let y := eval (d*x) (clear d p).2
    change d*(k*a+(d*x)*y)=(d*k)*(a+x*eval x p)
    calc
      d*(k*a+(d*x)*y)=(d*k)*a+(d*x)*(d*y) := by
        rw [distribute,slide d k a,switch d (d*x) y]
      _=(d*k)*a+(d*x)*(k*eval x p) := congrArg (fun z=>(d*k)*a+(d*x)*z) ih
      _=(d*k)*(a+x*eval x p) := by rw [pair_mul d x k,←distribute]

def stretch (d w : Int) : List Int→List Int
  | [] => []
  | a::p => (w*a)::stretch d (w*d) p

theorem stretch_eval (d w x : Int) (p : List Int) :
    eval x (stretch d w p)=w*eval (d*x) p := by
  induction p generalizing w with
  | nil => exact (Int.mul_zero _).symm
  | cons a p ih =>
    change w*a+x*eval x (stretch d (w*d) p)=w*(a+(d*x)*eval (d*x) p)
    rw [ih,distribute,switch x (w*d),slide w d,slide d x]

def cofactor (d n : Int) (p : List Int) : List Int :=
  stretch d d (divide n (clear d p).2).2

theorem exact_scale_factor_eval (d n : Int) (p : List Int) (hz : CrossRoot d n p) (x : Int) :
    (clear d p).1*eval x p=(d*x-n)*eval x (cofactor d n p) := by
  have e := factor_exact n (clear d p).2 hz (d*x)
  unfold cofactor
  rw [stretch_eval]
  exact (clear_eval d x p).symm.trans
    ((congrArg (fun z=>d*z) e).trans (switch _ _ _))

def factorRow (d n : Int) : List Int := [-n,d]

theorem factor_eval (d n x : Int) : eval x (factorRow d n)=d*x-n := by
  change -n+x*(d+x*0)=d*x-n
  rw [Int.mul_zero,Int.add_zero,timesComm x d,Int.sub_eq_add_neg,
    PairArithmetic.comm (-n)]

theorem exact_scale_factor_coeff (d n : Int) (p : List Int) (hz : CrossRoot d n p) (k : Nat) :
    coefficients (scale (clear d p).1 p) k=
      coefficients (product (factorRow d n) (cofactor d n p)) k := by
  apply eval_identifies
  intro x
  rw [scale_eval,product_eval,factor_eval]
  exact exact_scale_factor_eval d n p hz x

#print axioms check_exact
#print axioms stock_live
#print axioms clear_eval
#print axioms stretch_eval
#print axioms exact_scale_factor_coeff
end CoefficientPole.RationalSynthetic

