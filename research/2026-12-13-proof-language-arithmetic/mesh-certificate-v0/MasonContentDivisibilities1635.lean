import MasonCanonicalMeetJoinDivides1635
import MasonActualMergeAdapter1625
import MasonWeightedActual1620
set_option autoImplicit false
namespace CoefficientPole.MasonContentDivisibilities
open MasonNestedPairwise (Each Pairwise)
open MasonSingleAcrossRoster (Row Good)
open StockSparseBasis (Entry taggedProduct)
open ListDegree (coefficients)
open IntegerRowArithmetic (product product_eval scale scale_eval eval_identifies)
open IntegerSynthetic (eval)
open MasonSignedContentReadout (signed)
open PairArithmetic SignedOrderCore
open StockPolynomialPacking (Divides)

def scaleBelow {d p a : Row} {c : Int}
    (H : ∀ k, coefficients p k=coefficients (scale c a) k)
    (D : Divides d a) (hs : D.stock=1) : Divides d p :=
  ⟨1,by decide,scale c D.q,by
    apply eval_identifies
    intro x
    have e := FinitePolynomialPacking.eval_identical _ _ H x
    have f := FinitePolynomialPacking.eval_identical _ _ D.exact x
    rw [scale_eval,hs,Int.one_mul,product_eval] at f
    rw [scale_eval,Int.one_mul,product_eval,scale_eval,e,scale_eval,f,switch c]⟩

def scaleAbove {j p a : Row} {c C k : Int}
    (H : ∀ i, coefficients p i=coefficients (scale c a) i)
    (D : Divides a j) (hs : D.stock=1) (E : C=c*k) :
    Divides p (scale C j) :=
  ⟨1,by decide,scale k D.q,by
    apply eval_identifies
    intro x
    have e := FinitePolynomialPacking.eval_identical _ _ H x
    have f := FinitePolynomialPacking.eval_identical _ _ D.exact x
    rw [scale_eval,hs,Int.one_mul,product_eval] at f
    rw [scale_eval,Int.one_mul,product_eval,scale_eval,e,scale_eval,E,f,
      slide,slide,switch k,scale_eval]⟩

abbrev actualGoods {p : Row} {O : MasonCompactReport.Output p}
    (H : MasonCompactReport.compute p=some O) :=
  MasonWeightedActual.goods (MasonActualMergeAdapter.packet H)

def actualRows {p q : Row} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    MasonActualMeetJoin.Reports A.entries B.entries :=
  MasonActualMeetJoin.compute _ _ (actualGoods P) (actualGoods Q) A.pairwise B.pairwise

structure Actual {p q : Row} {es fs : List Entry} (S : MasonActualMeetJoin.Reports es fs)
    (C : Int) where
  meetLeft : Divides (taggedProduct S.meetRows) p
  meetRight : Divides (taggedProduct S.meetRows) q
  joinLeft : Divides p (scale C (taggedProduct S.joinRows))
  joinRight : Divides q (scale C (taggedProduct S.joinRows))
  stockOne : meetLeft.stock=1 ∧ meetRight.stock=1 ∧ joinLeft.stock=1 ∧ joinRight.stock=1

def actual {p q : Row} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B)
    {C a b : Int} (E : C=signed p*a) (F : C=signed q*b) :
    Actual (p:=p) (q:=q) (actualRows P Q) C := by
  let W := MasonCanonicalMeetJoinDivides.witnesses _ _ (actualGoods P) (actualGoods Q) A.pairwise B.pairwise
  let H := MasonCanonicalMeetJoinDivides.stocks_one _ _ (actualGoods P) (actualGoods Q) A.pairwise B.pairwise
  exact ⟨scaleBelow A.identity W.1 H.1,scaleBelow B.identity W.2.1 H.2.1,
    scaleAbove A.identity W.2.2.1 H.2.2.1 E,scaleAbove B.identity W.2.2.2 H.2.2.2 F,⟨rfl,rfl,rfl,rfl⟩⟩

def product_content {p q : Row} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    Actual (p:=p) (q:=q) (actualRows P Q) (signed p * signed q) :=
  actual P Q rfl (timesComm _ _)

#print axioms scaleBelow
#print axioms scaleAbove
#print axioms actual
#print axioms product_content
end CoefficientPole.MasonContentDivisibilities
