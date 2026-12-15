import MasonCommonProduct1600
set_option autoImplicit false
namespace CoefficientPole.MasonSparseGlue
open StockSparseBasis (Entry compact)
open StockSparsePadding (Shape Slots pad pad_gap pad_fill shape_cert)
open StockPolynomialPacking (Bezout)
open MasonNestedPairwise (Each)
open MasonDisjointProduct (Row Cross)
open MasonExternalSparse (Packet toDense dense_compact)
open IntegerRowArithmetic (product)

private def unitLeft (q : Row) : Bezout [1] q := by
  refine ⟨1,by decide,[1],[],?_⟩
  apply IntegerRowArithmetic.eval_identifies
  intro x
  rw [IntegerRowArithmetic.plus_eval,IntegerRowArithmetic.product_eval,IntegerRowArithmetic.product_eval]
  change (1+x*0)*(1+x*0)+IntegerSynthetic.eval x q*0=1+x*0
  rw [Int.mul_zero,Int.add_zero,Int.mul_zero,Int.add_zero,Int.one_mul]

private def unitAll (r : List Row) : Each (Bezout [1] ·) r :=
  match r with
  | [] => .nil
  | q::qs => .cons (unitLeft q) (unitAll qs)

def padRight (p : Row) {n h : Nat} {entries : List Entry} (T : Slots n h entries) :
    Each (Bezout p ·) (entries.map Prod.snd) → Each (Bezout p ·) (pad n h entries) :=
  match T with
  | .done _ => fun _=>.nil
  | .gap U => fun C=>by rw [pad_gap U]; exact .cons (RationalLinearBezout.swap (unitLeft p)) (padRight p U C)
  | .fill _ U => fun C=>by
    rw [pad_fill]
    cases C with
    | cons h t => exact .cons h (padRight p U t)

def padCross {n a m b : Nat} {es fs : List Entry} (T : Slots n a es) (U : Slots m b fs) :
    Cross (es.map Prod.snd) (fs.map Prod.snd) → Cross (pad n a es) (pad m b fs) :=
  match T with
  | .done _ => fun _=>.nil
  | .gap V => fun C=>by rw [pad_gap V]; exact .cons (unitAll _) (padCross V U C)
  | .fill _ V => fun C=>by
    rw [pad_fill]
    cases C with
    | cons h t => exact .cons (padRight _ U h) (padCross V U t)

def mergeRows {p q : Row} {a b : Nat} {es fs : List Entry}
    (A : Slots 1 a es) (B : Slots 1 b fs) (P : Packet p es) (Q : Packet q fs) : List Entry :=
  compact 1 (MasonCommonProduct.commonRows (toDense A P) (toDense B Q)
    (dense_compact A P) (dense_compact B Q))

theorem external_product {p q : Row} {a b : Nat} {es fs : List Entry}
    (A : Slots 1 a es) (B : Slots 1 b fs) (P : Packet p es) (Q : Packet q fs)
    (C : Cross (es.map Prod.snd) (fs.map Prod.snd)) :
    ∃ O : MasonCompactReport.Output (product p q),MasonCompactReport.compute (product p q)=some O ∧
      O.entries=mergeRows A B P Q :=
  MasonCommonProduct.actual_product_any_span (toDense A P) (toDense B Q)
    (dense_compact A P) (dense_compact B Q) (padCross A B C)

#print axioms padCross
#print axioms external_product
end CoefficientPole.MasonSparseGlue
