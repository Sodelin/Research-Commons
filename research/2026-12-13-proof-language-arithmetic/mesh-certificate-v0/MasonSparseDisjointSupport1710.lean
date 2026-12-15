import MasonSparseSupportCheck1700
import MasonDisjointProduct1555
import MasonOuterWeightedActual1620
import MasonContentDivisibilities1635
set_option autoImplicit false
namespace CoefficientPole.MasonSparseDisjointSupport
open MasonSparseSupportCheck (Report)
open MasonNestedPairwise (Each Pairwise)
open MasonDisjointProduct (Row Cross)
open MasonIndependentRoster (radical)
open MasonSparseRadicalRead (read sparseRel)
open StockPolynomialPacking (Divides Bezout)
open StockSparseBasis (Entry)
open MasonActualLayers (moveDivisor)
open MasonStripScale (flip)
open MasonRawRadical (quotient)
open StockEuclideanTransfer (trans)
open DerivativeQuotient (inheritBezoutClean)
open IntegerRowArithmetic (product)

private def left (p q : Row) : Divides p (product p q) :=
  MasonSingleAcrossRoster.product_left_divides p q

private def right (p q : Row) : Divides q (product p q) :=
  MasonSquarefreeSplit.swapped (left p q)

def dividesSupport : (rs : List Row) → Each (Divides · (radical rs)) rs
  | [] => .nil
  | p::ps => .cons (left p _) ((dividesSupport ps).changePred (fun h=>trans h (right p _)))

def allFactors {p : Row} {O : MasonCompactReport.Output p} (P : MasonCompactReport.compute p=some O) :
    Each (Divides · (quotient p)) (O.entries.map Prod.snd) :=
  let H := MasonStripScale.move (flip (sparseRel P)) (StockEuclideanTransfer.self (read O.entries))
  (dividesSupport (O.entries.map Prod.snd)).changePred (fun d=>trans d H)

def cross {p q : Row} {ps qs : List Row} (P : Each (Divides · p) ps) (Q : Each (Divides · q) qs)
    (B : Bezout p q) : Cross ps qs :=
  match P with
  | .nil => .nil
  | .cons (x:=r) h t => .cons (Q.changePred (J:=fun z=>Bezout r z) (fun k=>inheritBezoutClean h k B)) (cross t Q B)

structure AllCross {a b c : Row} (O : Report a b c) where
  ab : Cross (O.ra.entries.map Prod.snd) (O.rb.entries.map Prod.snd)
  ac : Cross (O.ra.entries.map Prod.snd) (O.rc.entries.map Prod.snd)
  bc : Cross (O.rb.entries.map Prod.snd) (O.rc.entries.map Prod.snd)

def allCross {a b c : Row} (O : Report a b c) : AllCross O :=
  let A := allFactors O.actualA
  let B := allFactors O.actualB
  let C := allFactors O.actualC
  ⟨cross A B O.proof.ab,cross A C O.proof.ac,cross B C O.proof.bc⟩

def eachAppend {F : Row → Type} {a b : List Row} (A : Each F a) (B : Each F b) : Each F (a++b) :=
  match A with
  | .nil => B
  | .cons h t => .cons h (eachAppend t B)

def crossAppend {a b c : List Row} (L : Cross a b) (R : Cross a c) : Cross a (b++c) :=
  match L,R with
  | .nil,.nil => .nil
  | .cons H T,.cons I S => .cons (eachAppend H I) (crossAppend T S)

def pairsAppend {a b : List Row} (A : Pairwise a) (B : Pairwise b) (C : Cross a b) : Pairwise (a++b) :=
  match A,C with
  | .nil,.nil => B
  | .cons H T,.cons E U => .cons (eachAppend H E) (pairsAppend T B U)

abbrev inputEntries {a b c : Row} (O : Report a b c) :=
  O.ra.entries++(O.rb.entries++O.rc.entries)

def pairs {a b c : Row} (O : Report a b c) : Pairwise ((inputEntries O).map Prod.snd) := by
  unfold inputEntries
  rw [List.map_append,List.map_append]
  let C := allCross O
  exact pairsAppend O.ra.pairwise (pairsAppend O.rb.pairwise O.rc.pairwise C.bc) (crossAppend C.ab C.ac)

def goods {a b c : Row} (O : Report a b c) :
    Each MasonSingleAcrossRoster.Good ((inputEntries O).map Prod.snd) := by
  unfold inputEntries
  rw [List.map_append,List.map_append]
  exact eachAppend (MasonContentDivisibilities.actualGoods O.actualA)
    (eachAppend (MasonContentDivisibilities.actualGoods O.actualB) (MasonContentDivisibilities.actualGoods O.actualC))

#print axioms dividesSupport
#print axioms allCross
#print axioms pairs
#print axioms goods
end CoefficientPole.MasonSparseDisjointSupport
