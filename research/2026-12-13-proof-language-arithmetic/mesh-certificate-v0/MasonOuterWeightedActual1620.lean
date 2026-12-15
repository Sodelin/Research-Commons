import MasonOuterWeights1620
import MasonWeightedActual1620
set_option autoImplicit false
namespace CoefficientPole.MasonOuterWeightedActual
open MasonOuterWeights
open MasonSingleAcrossRoster (Row Good Columns)
open MasonOuterOverlap (Trace Refined)
open MasonNestedPairwise (Each Pairwise)
open StockSparseBasis (Entry taggedProduct)
open MasonWeightedPacket (tagResult)
open MasonExternalSparse (Packet external_agrees)
open MasonTagCoalesce (Atom coalesce coalesceAtoms coalescePairs)
open MasonOverlapCompiler (stripEach stripPairs strip_eval)
open ListDegree (last_exact coefficients diffList)
open IntegerRowArithmetic (product product_eval scale_coeff eval_identifies)
open IntegerSynthetic (eval)

abbrev Positive (es : List Entry) := ∀ e,e∈es → 0<e.1

private theorem positive_cons (e : Entry) (es : List Entry) (h : 0<e.1) (P : Positive es) :
    Positive (e::es) := by
  intro a A
  cases A with
  | head => exact h
  | tail _ t => exact P a t

private theorem positive_tail (e : Entry) (es : List Entry) (P : Positive (e::es)) : Positive es :=
  fun r h=>P r (.tail _ h)

private theorem pos_append {a b : List Row} (A : Weights a) (B : Weights b)
    (P : Positive (entries A)) (Q : Positive (entries B)) : Positive (entries (append A B)) := by
  induction A with
  | nil => exact Q
  | cons n A ih => exact positive_cons _ _ (P _ (.head _)) (ih (positive_tail _ _ P))

private theorem pos_columns (e : Nat) (ep : 0<e) {g r q : List Row}
    (C : Columns g r q) (W : Weights q) (P : Positive (entries W)) :
    Positive (entries (common e C W)) ∧ Positive (entries (residual C W)) := by
  induction C with
  | nil =>
    cases W
    have E : Positive [] := by intro w h; cases h
    exact ⟨E,E⟩
  | cons eq G R sep C ih =>
    cases W with
    | @cons row rest n W =>
      change Positive ((n,_)::entries W) at P
      have H := ih W (positive_tail _ _ P)
      have hn : 0<n := P _ (.head _)
      exact ⟨positive_cons _ _ (Nat.lt_of_lt_of_le ep (Nat.le_add_right _ _)) H.1,
        positive_cons _ _ hn H.2⟩

theorem positive {a b out : List Row} (T : Trace a b out) (A : Weights a) (B : Weights b)
    (P : Positive (entries A)) (Q : Positive (entries B)) :
    Positive (entries (weights T A B)) := by
  induction T with
  | done => cases A; exact Q
  | step S C T ih =>
    cases A with
    | @cons row rest e A =>
      change Positive ((e,_)::entries A) at P
      have h := P _ (.head _)
      have X := pos_columns e h C B Q
      exact positive_cons _ _ h (pos_append _ _ X.1 (ih A _ (positive_tail _ _ P) X.2))

def rawTags (a b : List Entry) (A : Each Good (a.map Prod.snd)) (B : Each Good (b.map Prod.snd))
    (Pa : Pairwise (a.map Prod.snd)) (Pb : Pairwise (b.map Prod.snd)) : List Entry :=
  entries (weights (MasonOuterOverlap.compile A B Pa Pb).trace (fromEntries a) (fromEntries b))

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

/-- Full raw recipe: split the two rosters, add tags to common rows,
    then coalesce all equal-weight rows and erase canonical units. -/
def packet (a b : List Entry) (A : Each Good (a.map Prod.snd)) (B : Each Good (b.map Prod.snd))
    (Pa : Pairwise (a.map Prod.snd)) (Pb : Pairwise (b.map Prod.snd)) :
    Packet (product (taggedProduct a) (taggedProduct b)) (tagResult (rawTags a b A B Pa Pb)) := by
  let T := MasonOuterOverlap.compile A B Pa Pb
  let W := weights T.trace (fromEntries a) (fromEntries b)
  have E := rows_exact W
  let P : Pairwise ((entries W).map Prod.snd) := E.symm ▸ T.separated
  let F : Each Atom ((entries W).map Prod.snd) := E.symm ▸ T.good.changePred atom
  let Z := coalesceAtoms F P
  let C := stripEach Z
  refine ⟨C.changePred (fun r=>r.canonical),sf C,stripPairs (coalescePairs P),1,1,by decide,by decide,?_⟩
  intro k
  rw [scale_coeff,scale_coeff,Int.one_mul,Int.one_mul]
  apply eval_identifies
  intro x
  change eval x (product (taggedProduct a) (taggedProduct b)) =
    eval x (taggedProduct (MasonOverlapCompiler.stripUnits (coalesce (entries W))))
  rw [strip_eval Z,MasonTagCoalesce.exact_eval,product_eval]
  have I := exact_eval T.trace (fromEntries a) (fromEntries b) x
  change eval x (taggedProduct (entries W))=
    eval x (taggedProduct (entries (fromEntries a)))*eval x (taggedProduct (entries (fromEntries b))) at I
  rw [from_entries,from_entries] at I
  exact I.symm

theorem actual (a b : List Entry) (A : Each Good (a.map Prod.snd)) (B : Each Good (b.map Prod.snd))
    (Pa : Pairwise (a.map Prod.snd)) (Pb : Pairwise (b.map Prod.snd))
    (P : Positive a) (Q : Positive b) :
    ∃ out : MasonCompactReport.Output (product (taggedProduct a) (taggedProduct b)),
      MasonCompactReport.compute (product (taggedProduct a) (taggedProduct b))=some out ∧
      out.entries=tagResult (rawTags a b A B Pa Pb) :=
  external_agrees (MasonWeightedActual.terminal_shape _
    (positive (MasonOuterOverlap.compile A B Pa Pb).trace (fromEntries a) (fromEntries b)
      ((from_entries a).symm ▸ P) ((from_entries b).symm ▸ Q))) (packet a b A B Pa Pb)

#print axioms positive
#print axioms packet
#print axioms actual
end CoefficientPole.MasonOuterWeightedActual

