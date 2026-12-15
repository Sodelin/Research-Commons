import MasonPseudoDivisionRun
import MasonStockPacking1250
set_option autoImplicit false
namespace CoefficientPole.StockEuclideanTransfer
open IntegerPseudoDivision
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockPolynomialPacking (Divides)
open IntegerVanishing (product_nonzero)
open FinitePolynomialPacking (eval_identical)
open SignedOrderCore PairArithmetic

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a, slide a, switch b c d]

/-- Stock divisibility composes without requiring a unit quotient. -/
def trans {g p q : List Int} (A : Divides g p) (B : Divides p q) : Divides g q where
  stock := A.stock * B.stock
  live := product_nonzero A.live B.live
  q := product A.q B.q
  exact := by
    apply eval_identifies
    intro x
    have ha := eval_identical _ _ A.exact x
    have hb := eval_identical _ _ B.exact x
    rw [scale_eval,product_eval] at ha hb
    rw [scale_eval,product_eval,product_eval,slide,hb,←slide,ha,slide]

/-- Every stock divisor of the dividend and divisor divides the remainder. -/
def forward {g p q : List Int} {s : Step} (H : EvalCert p q s)
    (P : Divides g p) (Q : Divides g q) : Divides g s.remainder where
  stock := P.stock * Q.stock
  live := product_nonzero P.live Q.live
  q := PolynomialPowerWronskian.minusRow (scale (Q.stock*s.stock) P.q)
    (scale P.stock (product Q.q s.term))
  exact := by
    apply eval_identifies
    intro x
    have h := H.2 x
    have hp := eval_identical _ _ P.exact x
    have hq := eval_identical _ _ Q.exact x
    rw [scale_eval,product_eval] at hp hq
    rw [scale_eval,product_eval,PolynomialPowerWronskian.minusRow,
        plus_eval,scale_eval,scale_eval,scale_eval,product_eval]
    have E : (Q.stock*s.stock)*eval x P.q * eval x g +
        (-1*(P.stock*(eval x Q.q*eval x s.term)))*eval x g =
        (P.stock*Q.stock)*(s.stock*eval x p) -
          (P.stock*Q.stock)*(eval x q*eval x s.term) := by
      have l : (Q.stock*s.stock)*eval x P.q * eval x g =
        (P.stock*Q.stock)*(s.stock*eval x p) := by
        calc
          _ = (Q.stock*s.stock)*(eval x g * eval x P.q) := by rw [slide (Q.stock*s.stock), timesComm (eval x P.q) (eval x g)]
          _ = _ := by rw [← hp, ←slide (Q.stock*s.stock), timesComm (Q.stock*s.stock) P.stock, slide P.stock, slide Q.stock, ←slide P.stock]
      have r : (P.stock*(eval x Q.q*eval x s.term))*eval x g =
        (P.stock*Q.stock)*(eval x q*eval x s.term) := by
        calc
          _ = (P.stock*eval x s.term)*(eval x g*eval x Q.q) := by
            rw [slide P.stock, timesComm (eval x Q.q * eval x s.term) (eval x g),←slide (eval x g),
              timesComm (eval x g * eval x Q.q) (eval x s.term), ←slide P.stock]
          _ = _ := by rw [← hq, grid, timesComm (eval x s.term) (eval x q)]
      have negleft (a b : Int) : (-a)*b = -(a*b) := by
        rw [timesComm (-a) b,timesNeg,timesComm b a]
      rw [timesComm (-1),timesNeg,timesComm _ 1,Int.one_mul,negleft,l,r,Int.sub_eq_add_neg]
    rw [distribute,timesComm (eval x g),timesComm (eval x g),E,h,distribute]
    rw [Int.sub_eq_add_neg, asc, comm _ (-( (P.stock*Q.stock)*(eval x q*eval x s.term))),
      ←asc, inverse, comm 0, Int.add_zero]

/-- The converse needs only the usual nonzero pseudo-division stock. -/
def backward {g p q : List Int} {s : Step} (H : EvalCert p q s)
    (Q : Divides g q) (R : Divides g s.remainder) : Divides g p where
  stock := (Q.stock * R.stock) * s.stock
  live := product_nonzero (product_nonzero Q.live R.live) H.1
  q := plus (scale R.stock (product Q.q s.term)) (scale Q.stock R.q)
  exact := by
    apply eval_identifies
    intro x
    have hq := eval_identical _ _ Q.exact x
    have hr := eval_identical _ _ R.exact x
    rw [scale_eval,product_eval] at hq hr
    rw [scale_eval,product_eval,plus_eval,scale_eval,scale_eval,product_eval,
      slide,H.2 x,distribute,distribute]
    have l : (Q.stock * R.stock)*(eval x q * eval x s.term) =
        eval x g * (R.stock*(eval x Q.q * eval x s.term)) := by
      rw [grid,hq,slide (eval x g),
        timesComm (eval x Q.q) (R.stock*eval x s.term), slide R.stock,
        timesComm (eval x s.term) (eval x Q.q)]
    have r : (Q.stock * R.stock)*eval x s.remainder = eval x g * (Q.stock * eval x R.q) := by
      rw [slide Q.stock,hr,switch Q.stock (eval x g)]
    rw [l,r]

def self (g : List Int) : Divides g g where
  stock := 1
  live := by intro h; cases h
  q := [1]
  exact := by
    apply eval_identifies
    intro x
    rw [scale_eval,product_eval,Int.one_mul]
    have E : eval x [1] = 1 := by
      change 1 + x * 0 = 1
      rw [Int.mul_zero,Int.add_zero]
    rw [E,timesComm,Int.one_mul]

def divides_zero {g q : List Int} (e : ListDegree.lastDegree q = none) : Divides g q where
  stock := 1
  live := by intro h; cases h
  q := []
  exact := by
    have z := ListDegree.last_spec q
    rw [e] at z
    apply eval_identifies
    intro x
    have H : eval x q = eval x [] := eval_identical _ _ z x
    rw [scale_eval,Int.one_mul,H,product_eval]
    change 0 = eval x g * 0
    rw [Int.mul_zero]

/-- Exact finite path ending at the first certified zero companion. -/
inductive Trace : List Int → List Int → List Int → Type where
  | stop {p q} : ListDegree.lastDegree q = none → Trace p q p
  | hop {p q d} (s : Step) : EvalCert p q s → Trace q s.remainder d → Trace p q d

/-- A terminal row stock-divides both original rows. -/
def common {p q d : List Int} (T : Trace p q d) : Divides d p × Divides d q :=
  match T with
  | .stop e => ⟨self p, divides_zero e⟩
  | .hop _ h tail =>
    let C := common tail
    ⟨backward h C.1 C.2, C.1⟩
termination_by structural T

/-- Every original common stock divisor stock-divides the terminal row. -/
def greatest {g p q d : List Int} (T : Trace p q d) (a : Divides g p)
    (b : Divides g q) : Divides g d :=
  match T with
  | .stop _ => a
  | .hop _ h tail => greatest tail b (forward h a b)
termination_by structural T

#print axioms common
#print axioms greatest
#print axioms self
#print axioms divides_zero
#print axioms trans
#print axioms forward
#print axioms backward
end CoefficientPole.StockEuclideanTransfer
