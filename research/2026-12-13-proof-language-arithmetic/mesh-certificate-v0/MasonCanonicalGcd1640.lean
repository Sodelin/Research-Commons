import MasonOverlapExcess1640
import MasonContentDivisibilities1635
import MasonBilateralActual1625
set_option autoImplicit false
namespace CoefficientPole.MasonCanonicalGcd
open MasonOuterWeights MasonOverlapMeetJoin MasonOverlapExcess MasonOverlapCanonical
open MasonSingleAcrossRoster (Row Good)
open MasonNestedPairwise (Each Pairwise)
open MasonWeightedDivisibility (powered)
open StockSparseBasis (Entry taggedProduct)
open StockPolynomialPacking (Divides Bezout)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product product_eval scale_eval eval_identifies)
open ListDegree (coefficients)

structure Shares (g j p q : Row) where
  a : Row
  b : Row
  coprime : Bezout a b
  left : ∀ x, eval x p=eval x g*eval x a
  right : ∀ x, eval x q=eval x g*eval x b
  join : ∀ x, eval x j=eval x g*(eval x a*eval x b)

def shares (es fs : List Entry) (A : Each Good (es.map Prod.snd)) (B : Each Good (fs.map Prod.snd))
    (Pa : Pairwise (es.map Prod.snd)) (Pb : Pairwise (fs.map Prod.snd)) :
    let O := MasonActualMeetJoin.compute es fs A B Pa Pb
    Shares (taggedProduct O.meetRows) (taggedProduct O.joinRows) (taggedProduct es) (taggedProduct fs) := by
  let T := MasonOuterOverlap.compile A B Pa Pb
  let P := pairs T.trace (fromEntries es) (fromEntries fs)
  let M := meet P
  let J := join P
  have Em (x : Int) : view M x=eval x (taggedProduct (canon (entries M))) :=
    (canonical_eval _ ((rows_exact M).symm ▸ T.good) ((rows_exact M).symm ▸ T.separated) x).symm
  have Ej (x : Int) : view J x=eval x (taggedProduct (canon (entries J))) :=
    (canonical_eval _ ((rows_exact J).symm ▸ T.good) ((rows_exact J).symm ▸ T.separated) x).symm
  refine ⟨powered (relabel leftEx P),powered (relabel rightEx P),excessCoprime P T.separated,?_,?_,?_⟩
  · intro x
    have h := MasonOverlapSideViews.left T.trace (fromEntries es) (fromEntries fs) x
    change view (relabel MasonOverlapSideViews.L P) x=eval x (taggedProduct (entries (fromEntries es))) at h
    rw [from_entries] at h
    exact h.symm.trans ((leftFactor P x).trans (congrArg (· * view (relabel leftEx P) x) (Em x)))
  · intro x
    have h := MasonOverlapSideViews.right T.trace (fromEntries es) (fromEntries fs) x
    change view (relabel MasonOverlapSideViews.R P) x=eval x (taggedProduct (entries (fromEntries fs))) at h
    rw [from_entries] at h
    exact h.symm.trans ((rightFactor P x).trans (congrArg (· * view (relabel rightEx P) x) (Em x)))
  · intro x
    exact (Ej x).symm.trans ((joinFactor P x).trans
      (congrArg (· * (view (relabel leftEx P) x * view (relabel rightEx P) x)) (Em x)))

def Shares.greatest {g j p q d : Row} (S : Shares g j p q)
    (D : Divides d p) (E : Divides d q) : Divides d g :=
  StockLinearClosure.commonGreatest S.left S.right S.coprime D E

def greatest (es fs : List Entry) (A : Each Good (es.map Prod.snd)) (B : Each Good (fs.map Prod.snd))
    (Pa : Pairwise (es.map Prod.snd)) (Pb : Pairwise (fs.map Prod.snd)) {d : Row}
    (D : Divides d (taggedProduct es)) (E : Divides d (taggedProduct fs)) :
    Divides d (taggedProduct (MasonActualMeetJoin.compute es fs A B Pa Pb).meetRows) :=
  (shares es fs A B Pa Pb).greatest D E

def actual_greatest {p q d : Row} {A : MasonCompactReport.Output p} {B : MasonCompactReport.Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B)
    (D : Divides d p) (E : Divides d q) :
    Divides d (taggedProduct (MasonContentDivisibilities.actualRows P Q).meetRows) :=
  greatest _ _ (MasonContentDivisibilities.actualGoods P) (MasonContentDivisibilities.actualGoods Q)
    A.pairwise B.pairwise
    (MasonStripScale.move (MasonBilateralActual.inputRel (MasonActualMergeAdapter.packet P)) D)
    (MasonStripScale.move (MasonBilateralActual.inputRel (MasonActualMergeAdapter.packet Q)) E)

#print axioms shares
#print axioms Shares.greatest
#print axioms greatest
#print axioms actual_greatest
end CoefficientPole.MasonCanonicalGcd
