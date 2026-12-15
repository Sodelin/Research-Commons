import MasonLeadTrim1445
import MasonPolynomialContent1445
import MasonStockRatioReduce1445
set_option autoImplicit false
namespace CoefficientPole.MasonNormalizedBasis
open MasonRawMultiplicityBasis (Basis)
open MasonStripScale (Rel flip)
open MasonStripRunScale (trans)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients)
open IntegerDegree (Degree)
open StockPolynomialContent (primitive content)
open IntegerRowArithmetic (scale_coeff)

private theorem divided_length (d : Nat) (p : List Int) :
    (StockPolynomialContent.divided d p).length=p.length := by
  induction p with
  | nil => rfl
  | cons x xs ih => exact congrArg Nat.succ ih

structure CanonicalRow (p : List Int) where
  row : List Int
  index : Nat
  degree : Degree (coefficients row) index
  tight : row.length=index+1
  positive : 0<coefficients row index
  primitiveContent : content row=1
  related : Rel p row

def canonicalRow (p : List Int) (h : Live p) : CanonicalRow p := by
  let A := MasonLeadTrim.orient h
  have l : Live A.q := ⟨A.degree,A.exact.2⟩
  let r := StockPolynomialContent.related l
  have c := StockPolynomialContent.exact_scale A.q A.degree
  rw [scale_coeff] at c
  have cpos : 0 < (Int.ofNat (content A.q):Int) :=
    Int.ofNat_lt.mpr (Nat.pos_of_ne_zero (StockPolynomialContent.content_live l))
  have pos : 0<coefficients (primitive A.q) A.degree :=
    SignedOrderCore.reflectPos cpos (c.symm ▸ A.leadingPositive)
  have D : Degree (coefficients (primitive A.q)) A.degree := by
    refine ⟨fun k K=>?_,Int.ne_of_gt pos⟩
    have X := StockPolynomialContent.exact_scale A.q k
    rw [scale_coeff,A.exact.1 k K] at X
    exact (IntegerVanishing.nonzero_factor r.ns).mp (by
      rw [PairArithmetic.timesComm]
      exact X)
  exact ⟨primitive A.q,A.degree,D,(divided_length _ _).trans A.spelling,pos,
    StockPolynomialContent.primitive_one l,trans A.stocks (flip r)⟩

def canonicalStocks (p : List Int) (l : Live p) : Σ r,Rel p r :=
  let C := canonicalRow p l
  ⟨C.row,C.related⟩

def positiveStocks {p : List Int} (B : Basis p) : Basis p :=
  if B.l < 0 then
    MasonStockRatioReduce.cancelExact B (-1) (-B.l) (-B.r) (by decide)
      ((Int.neg_mul_neg 1 B.l).trans (Int.one_mul _))
      ((Int.neg_mul_neg 1 B.r).trans (Int.one_mul _))
  else B

def compute (p : List Int) : Option (Basis p) :=
  (MasonRawMultiplicityBasis.compute p).map
    (fun B=>positiveStocks (MasonStockRatioReduce.reduce (MasonBasisRestock.normalize canonicalStocks B)))

def summary {p : List Int} (B : Basis p) := (B.rows,B.l,B.r)

theorem mixed_fixture : (compute [1,-1,-1,1]).map summary=
    some ([[1,1],[-1,1]],1,1) := rfl

#print axioms canonicalRow
#print axioms compute
#print axioms mixed_fixture
end CoefficientPole.MasonNormalizedBasis
