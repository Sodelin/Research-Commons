import MasonRawRationalLcm1820
import MasonGeneralRationalABC1740
set_option autoImplicit false
namespace CoefficientPole.MasonLiteralRationalLcm
open MasonGeneralRationalABC (Row)
open MasonRawRationalLcm (normal upperLeft upperRight least)
open IntegerPseudoEuclid (Live)
open StockPolynomialPacking (Divides)
open ListDegree (coefficients)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (scale scale_coeff scale_eval product product_eval eval_identifies)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)

/-- Literal exact division of rational rows with independent signed
    denominator stocks. The quotient is another actual rational row. -/
structure QDiv (g p : Row) where
  quotient : Row
  exact : ∀ k,(g.den*quotient.den)*coefficients p.num k =
    p.den*coefficients (product g.num quotient.num) k

def fromStocked {g p : Row} (D : Divides g.num p.num) : QDiv g p := by
  let q : Row := ⟨scale g.den D.q,p.den*D.stock,product_nonzero p.live D.live⟩
  refine ⟨q,?_⟩
  intro k
  have E := eval_identifies (scale (g.den*q.den) p.num)
    (scale p.den (product g.num q.num)) (fun x=>by
      have H := FinitePolynomialPacking.eval_identical _ _ D.exact x
      rw [scale_eval,product_eval] at H
      rw [scale_eval,scale_eval,product_eval]
      change (g.den*(p.den*D.stock))*eval x p.num = p.den*(eval x g.num*eval x (scale g.den D.q))
      rw [scale_eval,switch g.den p.den,slide p.den,slide g.den,H,switch g.den (eval x g.num)]) k
  exact (scale_coeff _ _ _).symm.trans (E.trans (scale_coeff _ _ _))

def toStocked {g p : Row} (D : QDiv g p) : Divides g.num p.num := by
  refine ⟨g.den*D.quotient.den,product_nonzero g.live D.quotient.live,scale p.den D.quotient.num,?_⟩
  intro k
  have H := (scale_coeff _ _ _).trans ((D.exact k).trans (scale_coeff _ _ _).symm)
  refine H.trans (eval_identifies (scale p.den (product g.num D.quotient.num))
    (product g.num (scale p.den D.quotient.num)) (fun x=>by
      rw [scale_eval,product_eval,product_eval,scale_eval,switch p.den (eval x g.num)]) k)

def monic {p q : Row} (P : Live p.num) (Q : Live q.num) : Row :=
  let N := normal P Q
  ⟨N.row,coefficients N.row N.index,Int.ne_of_gt N.positive⟩

def left {p q : Row} (P : Live p.num) (Q : Live q.num) : QDiv p (monic P Q) :=
  fromStocked (upperLeft P Q)

def right {p q : Row} (P : Live p.num) (Q : Live q.num) : QDiv q (monic P Q) :=
  fromStocked (upperRight P Q)

def universal {p q m : Row} (P : Live p.num) (Q : Live q.num)
    (A : QDiv p m) (B : QDiv q m) : QDiv (monic P Q) m :=
  fromStocked (least P Q (toStocked A) (toStocked B))

#print axioms fromStocked
#print axioms toStocked
#print axioms universal
end CoefficientPole.MasonLiteralRationalLcm
