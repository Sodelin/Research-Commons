import MasonRawRadical1435
import MasonIndependentRoster1515
import MasonActualMergeAdapter1625
import MasonCompactRecode1530
set_option autoImplicit false
namespace CoefficientPole.MasonSparseRadicalRead
open MasonCompactReport (Output)
open StockSparseBasis (Entry compact)
open MasonIndependentRoster (radical packet)
open MasonBasisProperties (Compact actual_compact)
open MasonNestedPairwise (Each)
open ListDegree (coefficients lastDegree last_exact)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (product product_eval scale_coeff eval_identifies)
open MasonRawRadical (quotient)
open MasonStripScale (Rel)
open IntegerDegree (Degree)
open StockQuotientDegree (derivativeDegrees)
open MasonCompactDomain (source_live)

abbrev read (es : List Entry) : List Int := radical (es.map Prod.snd)

def weight : List Entry → Nat
  | [] => 0
  | e::es => (lastDegree e.2).getD 0+weight es

theorem degree (es : List Entry) (A : Each Compact (es.map Prod.snd)) :
    Degree (coefficients (read es)) (weight es) := by
  induction es with
  | nil => exact (last_exact _ 0).mp rfl
  | cons e es ih =>
    cases e with
    | mk n p =>
      cases A with
      | cons P T =>
        change Degree (coefficients (product p (radical (es.map Prod.snd))))
          ((lastDegree p).getD 0+weight es)
        rw [(last_exact _ _).mpr P.exact]
        exact FiniteFactorDegrees.product_degree P.exact (ih T)

theorem eraseUnits {rs : List (List Int)} (P : Each Compact rs) (n : Nat) (x : Int) :
    eval x (read (compact n rs))=eval x (radical rs) := by
  induction P generalizing n with
  | nil => rfl
  | @cons r rs A T ih =>
    have e := (last_exact _ _).mpr A.exact
    cases h : A.degree with
    | zero =>
      rw [h] at e
      have u := StockSparseBasis.constant_unit A h
      have z : compact n (r::rs)=compact (n+1) rs := by rw [compact,e]
      rw [z,ih,u]
      change eval x (radical rs)=eval x (product [1] (radical rs))
      rw [product_eval]
      change eval x (radical rs)=(1+x*0)*eval x (radical rs)
      rw [Int.mul_zero,Int.add_zero,Int.one_mul]
    | succ k =>
      rw [h] at e
      have z : compact n (r::rs)=(n,r)::compact (n+1) rs := by rw [compact,e]
      rw [z]
      change eval x (product r (read (compact (n+1) rs)))=eval x (product r (radical rs))
      rw [product_eval,product_eval,ih]

def denseRel {p : List Int} (H : IntegerPseudoEuclid.Live p) (B : MasonRawMultiplicityBasis.Basis p) :
    Rel (quotient p) (radical B.rows) :=
  let D := derivativeDegrees p H
  StockRosterRemoved.removed (packet B) D.sourceExact D.divisorExact (ActualStockGcd.derivativeCommon p)
    ⟨B.l,B.r,B.liveL,B.liveR,fun k=>(scale_coeff _ _ _).symm.trans ((B.coeff k).trans (scale_coeff _ _ _))⟩

def sparseRel {p : List Int} {O : Output p} (P : MasonCompactReport.compute p=some O) :
    Rel (quotient p) (read O.entries) := by
  have H := source_live P
  unfold MasonCompactReport.compute at P
  split at P
  · cases P
  · rename_i B E
    have e := Option.some.inj P
    rw [←e]
    let T := denseRel H B
    have K : ∀ k,coefficients (radical B.rows) k=coefficients (read (compact 1 B.rows)) k := by
      apply eval_identifies
      intro x
      obtain ⟨N⟩ := actual_compact E
      exact (eraseUnits N 1 x).symm
    exact MasonStripRunScale.trans T (MasonCompactRecode.coefficientsAlias K)

theorem exactDegree {p : List Int} {O : Output p} (P : MasonCompactReport.compute p=some O)
    (D : StockQuotientDegree.Degrees (ActualStockGcd.derivativeCommon p).original) :
    D.quotient=weight O.entries :=
  MasonStripScale.same_degree (sparseRel P) D.quotientExact
    (degree _ (MasonActualMergeAdapter.packet P).positivePrimitive)

theorem strict {a b c : List Int} (O : MasonRawAllDegreesClean.Output a b c)
    {A : Output a} {B : Output b} {C : Output c}
    (P : MasonCompactReport.compute a=some A) (Q : MasonCompactReport.compute b=some B)
    (R : MasonCompactReport.compute c=some C) :
    let w := weight A.entries+weight B.entries+weight C.entries
    O.da.source<w ∧ O.db.source<w ∧ O.dc.source<w := by
  have H := O.strict
  dsimp only at H
  rw [exactDegree P O.da,exactDegree Q O.db,exactDegree R O.dc] at H
  exact H

#print axioms eraseUnits
#print axioms denseRel
#print axioms sparseRel
#print axioms exactDegree
#print axioms strict
end CoefficientPole.MasonSparseRadicalRead
