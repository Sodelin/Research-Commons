import MasonRawCertificate1305
set_option autoImplicit false
namespace CoefficientPole.DerivativeCommonFactors
open IntegerSynthetic (eval)
open StockPolynomialPacking
open IntegerRowArithmetic
open GlobalWronskianRow
open ListDegree (coefficients diffList)
open StockWronskianNonzero (row_eval wronskian_live)
open SignedOrderCore PairArithmetic
open IntegerDegree (Degree)

structure Common (g p : List Int) where
  original : Divides g p
  derived : Divides g (diffList p)

/-- A common divisor of a source and its derivative incurs a Wronskian
    divisor at that source, without listing any roots or irreducibles. -/
def left (g a b : List Int) (h : Common g a) : Divides g (row a b) where
  stock := h.original.stock*h.derived.stock
  live := IntegerVanishing.product_nonzero h.original.live h.derived.live
  q := PolynomialPowerWronskian.minusRow
    (scale h.original.stock (product h.derived.q b))
    (scale h.derived.stock (product h.original.q (diffList b)))
  exact := by
    apply eval_identifies
    intro x
    have A := FinitePolynomialPacking.eval_identical _ _ h.original.exact x
    have D := FinitePolynomialPacking.eval_identical _ _ h.derived.exact x
    rw [scale_eval,product_eval] at A D
    rw [scale_eval,row_eval,PolynomialPowerWronskian.minusRow,product_eval,plus_eval,scale_eval,scale_eval,scale_eval,
      product_eval,product_eval,timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul]
    have fact (a b c : Int) : a*(b-c)=a*b-a*c := by
      rw [timesComm a (b-c),subTimes,timesComm b a,timesComm c a]
    rw [fact,Int.sub_eq_add_neg]
    have l : (h.original.stock*h.derived.stock)*(eval x (diffList a)*eval x b)=
        eval x g*(h.original.stock*(eval x h.derived.q*eval x b)) := by
      rw [slide (h.original.stock),←slide h.derived.stock, D,
        slide (eval x g),switch h.original.stock (eval x g)]
    have r : (h.original.stock*h.derived.stock)*(eval x a*eval x (diffList b))=
        eval x g*(h.derived.stock*(eval x h.original.q*eval x (diffList b))) := by
      rw [timesComm h.original.stock h.derived.stock,slide h.derived.stock,←slide h.original.stock,
        A,slide (eval x g),switch h.derived.stock (eval x g)]
    rw [l,r,distribute,timesNeg]

def right (g a b : List Int) (h : Common g b) : Divides g (row a b) := by
  let l := left g b a h
  refine ⟨l.stock,l.live,scale (-1) l.q,?_⟩
  apply eval_identifies
  intro x
  have flip (k : Nat) := WronskianOwnerOrder.wronskian_flip (coefficients a) (coefficients b) k
  have W (k : Nat) : coefficients (row a b) k=coefficients (scale (-1) (row b a)) k := by
    rw [scale_coeff, GlobalWronskianRow.coefficient, GlobalWronskianRow.coefficient,
      timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul]
    exact flip k
  have e := FinitePolynomialPacking.eval_identical _ _ W x
  have z := FinitePolynomialPacking.eval_identical _ _ l.exact x
  rw [scale_eval] at e
  rw [scale_eval,product_eval] at z
  rw [scale_eval,product_eval,scale_eval,e,switch l.stock (-1),z,switch (-1) (eval x g)]

def sum (g a b c : List Int) (h : Common g c)
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k) : Divides g (row a b) := by
  let z := left g c b h
  refine ⟨z.stock,z.live,z.q,?_⟩
  intro k
  exact (scale_coeff _ _ _).trans ((congrArg (z.stock*·)
    (FinitePolynomialPacking.linear_owner rel k).symm).trans
      ((scale_coeff _ _ _).symm.trans (z.exact k)))

theorem three_budget (a b c ga gb gc : List Int) {i j u v w : Nat}
    (da : Degree (coefficients a) (i+1))
    (db : Degree (coefficients b) (j+1))
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (source : Bezout a b)
    (A : Common ga a) (B : Common gb b) (C : Common gc c)
    (ab : Bezout ga gb) (abc : Bezout (product ga gb) gc)
    (gA : Degree (coefficients ga) u) (gB : Degree (coefficients gb) v)
    (gC : Degree (coefficients gc) w) : u+v+w≤i+j+1 := by
  let z := packPair abc (packPair ab (left ga a b A) (right gb a b B)) (sum gc a b c C rel)
  obtain ⟨k,h⟩ := wronskian_live a b source da
  exact stock_degree_budget z
    (FinitePolynomialPacking.product_degree (FinitePolynomialPacking.product_degree gA gB) gC)
    (GlobalWronskianBudget.cap_row da.1 db.1) h

#print axioms right
#print axioms sum
#print axioms three_budget

#print axioms left
end CoefficientPole.DerivativeCommonFactors
