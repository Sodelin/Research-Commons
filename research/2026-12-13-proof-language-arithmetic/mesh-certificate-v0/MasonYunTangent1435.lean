import MasonYunPower1430
set_option autoImplicit false
namespace CoefficientPole.StockYunTangent
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open ListDegree (diffList)
open StockPolynomialPacking (Divides)
open FinitePolynomialPacking (eval_identical)
open SignedOrderCore PairArithmetic
open IntegerVanishing (product_nonzero)
open PolynomialPowerWronskian (power minusRow dprod_eval)

private theorem scalar (x z : Int) : eval x [z]=z := by
  change z+x*0=z
  rw [Int.mul_zero,Int.add_zero]

private theorem stocked_derivative {d p : List Int} (A : Divides d p) (x : Int) :
    A.stock*eval x (diffList p)=eval x (diffList d)*eval x A.q+eval x d*eval x (diffList A.q) := by
  have e := eval_identical _ _ (ActualStockGcdAlias.diff_alias A.exact) x
  have z := eval_identical (diffList (scale A.stock p)) (scale A.stock (diffList p))
      (fun k=>(ActualStockScale.diff_scaled (scale_coeff _ p) k).trans (scale_coeff _ _ _).symm) x
  rw [scale_eval] at z
  rw [z,dprod_eval] at e
  exact e

/-- The derivation Q·d/dx preserves the ideal of G when G divides Q·G′. -/
def tangent {g q a : List Int} (H : Divides g (product q (diffList g))) (A : Divides g a) :
    Divides g (product q (diffList a)) where
  stock := H.stock*A.stock
  live := product_nonzero H.live A.live
  q := plus (product H.q A.q) (scale H.stock (product q (diffList A.q)))
  exact := by
    apply eval_identifies
    intro x
    have E := stocked_derivative A x
    have T := eval_identical _ _ H.exact x
    rw [scale_eval,product_eval,product_eval] at T
    rw [scale_eval,product_eval,product_eval,plus_eval,product_eval,scale_eval,product_eval,
      slide H.stock A.stock,switch A.stock (eval x q),E,distribute,distribute,
      ←slide (eval x q) (eval x (diffList g)),←slide H.stock (eval x q*eval x (diffList g)),
      T,slide (eval x g),switch (eval x q) (eval x g),switch H.stock (eval x g),←distribute]

def base {p : List Int} :
    let g := (IntegerPseudoEuclid.combine p (diffList p)).row
    let A := ActualStockGcd.derivativeCommon p
    Divides g (product A.original.q (diffList g)) := by
  intro g A
  refine ⟨A.derived.stock,A.derived.live,StockYunObstruction.Delta p,?_⟩
  apply eval_identifies
  intro x
  have E := StockYunDelta.delta p x
  rw [scale_eval,product_eval,product_eval,timesComm (eval x A.original.q)]
  change A.derived.stock*(eval x (diffList g)*eval x A.original.q) =
     eval x g*eval x (minusRow (scale A.original.stock A.derived.q)
       (scale A.derived.stock (diffList A.original.q)))
  rw [minusRow,plus_eval,scale_eval,scale_eval,scale_eval,timesComm (-1),timesNeg,
     timesComm _ 1,Int.one_mul]
  exact E.symm

/-- Divide once through one extra formal derivative. The exact power rule
    accounts for the derivative of the previously carried multiplier. -/
def powerStep {g q a : List Int} (n : Nat) (H : Divides g (product q (diffList g)))
    (A : Divides g (product (power q (n+1)) a)) :
    Divides g (product (power q (n+2)) (diffList a)) := by
  let Z := product (power q (n+1)) a
  let C := tangent H A
  let m := Int.ofNat (n+1)
  apply StockLinearClosure.linear C A [1] (scale (-m) (diffList q))
  intro x
  have N (n : Nat) : eval x (power q (n+1))=eval x q*eval x (power q n) :=
    product_eval _ _ _
  change eval x (product (power q (n+2)) (diffList a))=
    eval x (product q (diffList Z))*eval x [1]+eval x Z*eval x (scale (-m) (diffList q))
  rw [product_eval,product_eval,scalar,timesComm _ 1,Int.one_mul,scale_eval,
    dprod_eval,StockSquarefreePower.derivative_eval,product_eval,distribute,N (n+1)]
  let s := eval x q
  let v := eval x (power q n)
  let w := eval x (power q (n+1))
  let d := eval x (diffList q)
  let z := eval x a
  let uz := eval x (diffList a)
  change (s*w)*uz=s*(v*(m*d)*z)+s*(w*uz)+(w*z)*(-m*d)
  have F : s*(v*(m*d)*z)=(w*z)*(m*d) := by
    have wv : w=s*v := N n
    rw [wv,slide v,←slide s v,timesComm (m*d) z,←slide (s*v)]
  have M : (-m)*d=-(m*d) := by rw [timesComm, timesNeg,timesComm d m]
  rw [F,M,timesNeg,comm ((w*z)*(m*d)),asc,inverse,Int.add_zero,slide s w]

#print axioms tangent
#print axioms base
#print axioms powerStep
end CoefficientPole.StockYunTangent
