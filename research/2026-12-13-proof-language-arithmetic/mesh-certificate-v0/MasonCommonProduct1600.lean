import MasonDisjointCanonical1555
import MasonExternalSparseEquiv1540
import MasonSparseExtension1525
set_option autoImplicit false
namespace CoefficientPole.MasonCommonProduct
open MasonRawMultiplicityBasis (Basis)
open MasonBasisProperties (Compact)
open MasonNestedPairwise (Each)
open MasonDisjointProduct (Row Cross Zip zip)
open MasonExternalSparse (fromDense toDense dense_compact)
open StockSparsePadding (compact_fits widen pad_extend restores_dense unitTail)
open StockSparseBasis (compact)
open StockPolynomialPacking (Bezout)
open IntegerRowArithmetic (product)
open PairArithmetic

def wide {p : Row} (B : Basis p) (C : Each Compact B.rows) (n : Nat) : Basis p :=
  toDense (widen (compact_fits 1 B.rows) n) (fromDense B C)

def wide_compact {p : Row} (B : Basis p) (C : Each Compact B.rows) (n : Nat) :
    Each Compact (wide B C n).rows :=
  dense_compact (widen (compact_fits 1 B.rows) n) (fromDense B C)

theorem wide_rows {p : Row} (B : Basis p) (C : Each Compact B.rows) (n : Nat) :
    (wide B C n).rows=B.rows++unitTail n := by
  change StockSparsePadding.pad 1 (B.rows.length+n) (compact 1 B.rows)=_
  rw [pad_extend (compact_fits 1 B.rows) n,restores_dense C]

theorem wide_erasure {p : Row} (B : Basis p) (C : Each Compact B.rows) (n j : Nat) :
    compact j (wide B C n).rows=compact j B.rows := by
  rw [wide_rows,StockSparsePadding.compact_append_unit]

theorem wide_stocks {p : Row} (B : Basis p) (C : Each Compact B.rows) (n : Nat) :
    ((wide B C n).l,(wide B C n).r)=(B.l,B.r) := rfl

private theorem unit_len (n : Nat) : (unitTail n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem wide_length {p : Row} (B : Basis p) (C : Each Compact B.rows) (n : Nat) :
    (wide B C n).rows.length=B.rows.length+n := by
  rw [wide_rows,List.length_append,unit_len]

private def unitLeft (q : Row) : Bezout [1] q := by
  refine ⟨1,by decide,[1],[],?_⟩
  apply IntegerRowArithmetic.eval_identifies
  intro x
  rw [IntegerRowArithmetic.plus_eval,IntegerRowArithmetic.product_eval,IntegerRowArithmetic.product_eval]
  change (1+x*0)*(1+x*0)+IntegerSynthetic.eval x q*0=1+x*0
  rw [Int.mul_zero,Int.add_zero,Int.mul_zero,Int.add_zero,Int.one_mul]

private def appendEach {F : Row → Type} {a b : List Row} (A : Each F a) (B : Each F b) :
    Each F (a++b) :=
  match A with
  | .nil => B
  | .cons h t => .cons h (appendEach t B)

private def rightUnits (p : Row) (n : Nat) : Each (Bezout p ·) (unitTail n) :=
  match n with
  | 0 => .nil
  | n+1 => .cons (RationalLinearBezout.swap (unitLeft p)) (rightUnits p n)

private def againstUnit (r : List Row) : Each (Bezout [1] ·) r :=
  match r with
  | [] => .nil
  | q::qs => .cons (unitLeft q) (againstUnit qs)

private def leftUnits (b : List Row) (n : Nat) : Cross (unitTail n) b :=
  match n with
  | 0 => .nil
  | n+1 => .cons (againstUnit b) (leftUnits b n)

def extendCross {a b : List Row} (X : Cross a b) (n m : Nat) :
    Cross (a++unitTail n) (b++unitTail m) :=
  appendEach (X.changePred (fun {r} h=>appendEach h (rightUnits r m))) (leftUnits (b++unitTail m) n)

def span {p q : Row} (A : Basis p) (B : Basis q) : Nat := max A.rows.length B.rows.length

def left {p q : Row} (A : Basis p) (B : Basis q) (C : Each Compact A.rows) : Basis p :=
  wide A C (span A B-A.rows.length)

def right {p q : Row} (A : Basis p) (B : Basis q) (C : Each Compact B.rows) : Basis q :=
  wide B C (span A B-B.rows.length)

theorem equal_lengths {p q : Row} (A : Basis p) (B : Basis q)
    (C : Each Compact A.rows) (D : Each Compact B.rows) :
    (left A B C).rows.length=(right A B D).rows.length := by
  unfold left right
  rw [wide_length,wide_length]
  exact (cut (Nat.le_max_left A.rows.length B.rows.length)).trans
    (cut (Nat.le_max_right A.rows.length B.rows.length)).symm

def commonRows {p q : Row} (A : Basis p) (B : Basis q)
    (C : Each Compact A.rows) (D : Each Compact B.rows) : List Row :=
  (zip (left A B C).rows (right A B D).rows (equal_lengths A B C D)).1

def commonCross {p q : Row} (A : Basis p) (B : Basis q)
    (C : Each Compact A.rows) (D : Each Compact B.rows) (X : Cross A.rows B.rows) :
    Cross (left A B C).rows (right A B D).rows := by
  unfold left right
  rw [wide_rows,wide_rows]
  exact extendCross X _ _

/-- The raw product report now handles arbitrary independent declared
    lengths. Only truly cross-coprime factor families are accepted here. -/
theorem actual_product_any_span {p q : Row} (A : Basis p) (B : Basis q)
    (C : Each Compact A.rows) (D : Each Compact B.rows) (X : Cross A.rows B.rows) :
    ∃ O : MasonCompactReport.Output (product p q),
      MasonCompactReport.compute (product p q)=some O ∧ O.entries=compact 1 (commonRows A B C D) :=
  MasonDisjointCanonical.actual_product (left A B C) (right A B D)
    (zip _ _ (equal_lengths A B C D)).2 (commonCross A B C D X)
    (wide_compact A C _) (wide_compact B D _)

theorem mixed_span : (zip [[1],[-1,1]] [[1,1],[1]] rfl).1=[[1,1],[-1,1]] := rfl

#print axioms wide_rows
#print axioms wide_stocks
#print axioms extendCross
#print axioms equal_lengths
#print axioms commonCross
#print axioms actual_product_any_span
#print axioms mixed_span
end CoefficientPole.MasonCommonProduct
