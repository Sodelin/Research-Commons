import MasonOverlapMeetJoin1630
import MasonOuterWeightedActual1620
set_option autoImplicit false
namespace CoefficientPole.MasonOverlapCanonical
open MasonOuterWeights MasonOverlapMeetJoin
open MasonSingleAcrossRoster (Row Good)
open MasonNestedPairwise (Each Pairwise)
open StockSparseBasis (Entry taggedProduct)
open MasonTagCoalesce (Atom coalesce coalesceAtoms coalescePairs)
open MasonOverlapCompiler (stripEach stripPairs strip_eval)
open MasonExternalSparse (Packet external_agrees)
open ListDegree (last_exact coefficients diffList)
open IntegerRowArithmetic (product product_eval scale_coeff eval_identifies)
open IntegerSynthetic (eval)

def nonzero : List Entry → List Entry
  | [] => []
  | (0,_)::es => nonzero es
  | (n+1,r)::es => (n+1,r)::nonzero es

def keepEach {F : Row → Type} : (es : List Entry) → Each F (es.map Prod.snd) →
    Each F ((nonzero es).map Prod.snd)
  | [],.nil => .nil
  | (0,_)::es,.cons _ t => keepEach es t
  | (_+1,_)::es,.cons h t => .cons h (keepEach es t)

def keepPairs : (es : List Entry) → Pairwise (es.map Prod.snd) →
    Pairwise ((nonzero es).map Prod.snd)
  | [],.nil => .nil
  | (0,_)::es,.cons _ t => keepPairs es t
  | (_+1,_)::es,.cons h t => .cons (keepEach es h) (keepPairs es t)

theorem keep_eval (es : List Entry) (x : Int) : eval x (taggedProduct (nonzero es)) = eval x (taggedProduct es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | mk n r =>
      cases n with
      | zero =>
        change eval x (taggedProduct (nonzero es))=eval x (product [1] (taggedProduct es))
        rw [ih,product_eval]
        change eval x (taggedProduct es)=(1+x*0)*eval x (taggedProduct es)
        rw [Int.mul_zero,Int.add_zero,Int.one_mul]
      | succ n =>
        change eval x (product (PolynomialPowerWronskian.power r (n+1)) (taggedProduct (nonzero es))) =
          eval x (product (PolynomialPowerWronskian.power r (n+1)) (taggedProduct es))
        rw [product_eval,product_eval,ih]

theorem keep_pos (es : List Entry) : MasonOuterWeightedActual.Positive (nonzero es) := by
  induction es with
  | nil => intro e h; cases h
  | cons e es ih =>
    cases e with
    | mk n r =>
      cases n with
      | zero => exact ih
      | succ n =>
        intro c h
        change c∈(n+1,r)::nonzero es at h
        cases h with
        | head => exact Nat.zero_lt_succ n
        | tail _ h => exact ih c h

private def atom {p : Row} (A : Good p) : Atom p :=
  ⟨A.normal,IntegerPseudoEuclid.constant_bezout p (diffList p) ((last_exact _ _).mp A.squarefree)⟩

private theorem sf {rs : List Row} (A : Each Atom rs) : ∀ p,p∈rs → StockSquarefree.Squarefree p := by
  induction A with
  | nil => intro p h; cases h
  | cons H t ih =>
    intro p h
    cases h with
    | head => exact StockSquarefree.clean_guard H.sf
    | tail _ h => exact ih p h

abbrev canon (es : List Entry) : List Entry := MasonWeightedPacket.tagResult (nonzero es)

theorem canonical_eval (es : List Entry) (A : Each Good (es.map Prod.snd)) (B : Pairwise (es.map Prod.snd))
    (x : Int) : eval x (taggedProduct (canon es))=eval x (taggedProduct es) := by
  let F := (keepEach es A).changePred atom
  let P := keepPairs es B
  change eval x (taggedProduct (MasonOverlapCompiler.stripUnits (coalesce (nonzero es))))=_
  rw [strip_eval (coalesceAtoms F P),MasonTagCoalesce.exact_eval,keep_eval]

def packet (es : List Entry) (A : Each Good (es.map Prod.snd)) (B : Pairwise (es.map Prod.snd)) :
    Packet (taggedProduct es) (canon es) := by
  let F := (keepEach es A).changePred atom
  let P := keepPairs es B
  let C := stripEach (coalesceAtoms F P)
  refine ⟨C.changePred (fun r=>r.canonical),sf C,stripPairs (coalescePairs P),1,1,by decide,by decide,?_⟩
  intro k
  rw [scale_coeff,scale_coeff,Int.one_mul,Int.one_mul]
  exact eval_identifies _ _ (fun x=>(canonical_eval es A B x).symm) k

theorem actual (es : List Entry) (A : Each Good (es.map Prod.snd)) (B : Pairwise (es.map Prod.snd)) :
    ∃ out : MasonCompactReport.Output (taggedProduct es),
      MasonCompactReport.compute (taggedProduct es)=some out ∧ out.entries=canon es :=
  external_agrees (MasonWeightedActual.terminal_shape _ (keep_pos es)) (packet es A B)

theorem actual_view {rs : List Row} (W : Weights rs) (A : Each Good rs) (B : Pairwise rs) :
    ∃ out : MasonCompactReport.Output (taggedProduct (entries W)),
      MasonCompactReport.compute (taggedProduct (entries W))=some out ∧ out.entries=canon (entries W) :=
  actual _ ((rows_exact W).symm ▸ A) ((rows_exact W).symm ▸ B)

#print axioms keep_eval
#print axioms canonical_eval
#print axioms actual_view
end CoefficientPole.MasonOverlapCanonical
