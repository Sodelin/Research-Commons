import MasonYunObstruction1425
set_option autoImplicit false
namespace CoefficientPole.StockYunPower
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (diffList)
open StockPolynomialPacking (Divides)
open FinitePolynomialPacking (eval_identical)
open SignedOrderCore PairArithmetic
open IntegerVanishing (product_nonzero)
open PolynomialPowerWronskian (power minusRow dprod_eval)

private theorem stocked_derivative {d p : List Int} (A : Divides d p) (x : Int) :
    A.stock*eval x (diffList p)=eval x (diffList d)*eval x A.q+eval x d*eval x (diffList A.q) := by
  have e := eval_identical _ _ (ActualStockGcdAlias.diff_alias A.exact) x
  have z := eval_identical (diffList (scale A.stock p)) (scale A.stock (diffList p))
      (fun k=>(ActualStockScale.diff_scaled (scale_coeff _ p) k).trans (scale_coeff _ _ _).symm) x
  rw [scale_eval] at z
  rw [z,dprod_eval] at e
  exact e

private theorem minusEval (x : Int) (p q : List Int) :
    eval x (minusRow p q)=eval x p+ -(eval x q) := by
  rw [minusRow,plus_eval,scale_eval,timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul]

def derivative_obstruction {d p : List Int}
    (Q : Divides d p) (Q' : Divides d (diffList p)) :
    Divides d (product (diffList d) Q.q) where
  stock := Q'.stock
  live := Q'.live
  q := minusRow (scale Q.stock Q'.q) (scale Q'.stock (diffList Q.q))
  exact := by
    apply eval_identifies
    intro x
    have W := eval_identical _ _ Q'.exact x
    rw [scale_eval,product_eval] at W
    have h := stocked_derivative Q x
    rw [scale_eval,product_eval,product_eval,minusEval,scale_eval,scale_eval,distribute,timesNeg,
      switch (eval x d) Q.stock,←W,switch Q.stock Q'.stock,h,distribute,
      switch Q'.stock (eval x d),asc,inverse,Int.add_zero]

private theorem grid (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem first_term (e z a u k d v w : Int) (H : e*(u*v)=d*w) :
    e*((z*(a*u)*k)*(d*v))=(d*(d*z))*((a*k)*w) := by
  have rearr : ((a*u)*k)*v=(a*k)*(u*v) := by
    rw [slide a u k,timesComm u k,←slide a k u,slide (a*k)]
  rw [slide z,grid z ((a*u)*k),timesComm z d,rearr,switch e (d*z),
    switch e (a*k),H,switch (a*k) d,←slide (d*z),timesComm (d*z) d]

private theorem second_term (e d z k v : Int) :
    e*((d*z)*k*(d*v))=(d*(d*z))*(e*(k*v)) := by
  rw [grid (d*z),timesComm (d*z) d,switch e (d*(d*z))]

private theorem next_eval (d : List Int) (n : Nat) (x : Int) :
    eval x (power d (n+1))=eval x d*eval x (power d n) :=
  product_eval _ _ _

/-- Power escalation half: a factor common to both the first quotient
    and its derivative creates one extra copy in G'·Q, when G already
    contains e≥1 copies. All scalars are computed nonzero stocks. -/
def raise_derivative {d p g : List Int} (n : Nat)
    (Q : Divides d p) (Q' : Divides d (diffList p))
    (G : Divides (power d (n+1)) g) :
    Divides (power d (n+2)) (product (diffList g) p) := by
  let W := derivative_obstruction Q Q'
  let a := Int.ofNat (n+1)
  let u := plus (product (scale a G.q) W.q) (scale W.stock (product (diffList G.q) Q.q))
  refine ⟨W.stock*(G.stock*Q.stock),product_nonzero W.live (product_nonzero G.live Q.live),u,?_⟩
  apply eval_identifies
  intro x
  have X := eval_identical _ _ Q.exact x
  have Y := eval_identical _ _ W.exact x
  have D := stocked_derivative G x
  rw [scale_eval,product_eval] at X
  rw [scale_eval,product_eval,product_eval] at Y
  rw [StockSquarefreePower.derivative_eval,next_eval] at D
  change G.stock*eval x (diffList g)=_ at D
  rw [scale_eval,product_eval,product_eval]
  unfold u
  rw [plus_eval,product_eval,scale_eval,scale_eval,product_eval,
    slide W.stock (G.stock*Q.stock),grid G.stock Q.stock,D,X,distributeLeft,distribute,
    first_term _ _ _ _ _ _ _ _ Y,second_term,←distribute,next_eval,next_eval]

#print axioms derivative_obstruction
#print axioms raise_derivative
end CoefficientPole.StockYunPower
