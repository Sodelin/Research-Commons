import MasonWeightedPacket1615
import MasonExternalSpanClean1550
set_option autoImplicit false
namespace CoefficientPole.MasonWeightedActual
open MasonSingleAcrossRoster (Good Row Columns right_exact)
open MasonNestedPairwise (Each Pairwise)
open StockSparseBasis (Entry taggedProduct)
open StockSparsePadding (Shape)
open PolynomialPowerWronskian (power)
open MasonWeightedPacket (tagResult packet)
open MasonExternalSparse (Packet external_agrees)
open MasonExternalSpan (span)
open IntegerRowArithmetic (product scale_coeff)
open ListDegree (coefficients)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)
open MasonStripScale (Rel)

theorem positiveTags (e : Nat) (es : List Entry) {gs rs : List Row}
    (C : Columns gs rs (es.map Prod.snd)) (E : 0<e) (S : ∀ x,x∈es → 0<x.1) :
    ∀ x,x∈MasonWeightedColumns.tags e es C → 0<x.1 := by
  induction es generalizing gs rs with
  | nil =>
    cases C
    intro x h
    cases h
  | cons t es ih =>
    cases C with
    | @cons g r q gs rs qs Eq G R b T =>
      intro y h
      change y∈(e+t.1,g)::(t.1,r)::MasonWeightedColumns.tags e es T at h
      cases h with
      | head => exact Nat.lt_of_lt_of_le E (Nat.le_add_right _ _)
      | tail _ h =>
        cases h with
        | head => exact S t (.head _)
        | tail _ h => exact ih T (fun w H=>S w (.tail _ H)) y h

theorem entry_positive (p : Row) (P : Good p) {e : Nat} (E : 0<e) (es : List Entry)
    (Q : Each Good (es.map Prod.snd)) (S : ∀ x,x∈es → 0<x.1) :
    ∀ x,x∈MasonWeightedColumns.entries p P e es Q → 0<x.1 := by
  intro x h
  cases h with
  | head => exact E
  | tail _ h => exact positiveTags e es (right_exact p P Q) E S x h

private theorem positiveCoalesced {es : List Entry} (P : ∀ r,r∈es→0<r.1) :
    ∀ r,r∈MasonTagCoalesce.coalesce es→0<r.1 := by
  induction es with
  | nil => intro r h; cases h
  | cons x xs ih =>
    intro r h
    cases MasonTagCoalesce.origins x r (MasonTagCoalesce.coalesce xs) h with
    | inl eq => exact eq.symm ▸ P x (.head _)
    | inr H =>
      obtain ⟨y,Y,e⟩ := H
      exact e.symm ▸ ih (fun z h=>P z (.tail _ h)) y Y

/-- No output span parameter: scan its greatest retained positive exponent
    after coalescing and unit erasure. -/
theorem terminal_shape (es : List Entry) (P : ∀ r,r∈es→0<r.1) :
    Shape 1 (span 1 (tagResult es)) (tagResult es) := by
  let X := tagResult es
  have M := (MasonExternalSpanClean.end_exact 1 (MasonExternalSpan.endAt 1 X) X).mp (Nat.le_refl _)
  refine ⟨fun e h=>?_,MasonOverlapCompiler.strip_order (MasonTagCoalesce.ordered es)⟩
  exact ⟨positiveCoalesced P e (MasonOverlapCompiler.member h),
    (MasonExternalSpanClean.reaches 1 X).symm ▸ M.2 e h,
    MasonOverlapCompiler.positiveRows h⟩

theorem actual (p : Row) (P : Good p) {e : Nat} (E : 0<e) (es : List Entry)
    (Q : Each Good (es.map Prod.snd)) (B : Pairwise (es.map Prod.snd)) (S : ∀ x,x∈es → 0<x.1) :
    ∃ out : MasonCompactReport.Output (product (power p e) (taggedProduct es)),
      MasonCompactReport.compute (product (power p e) (taggedProduct es))=some out ∧
      out.entries=tagResult (MasonWeightedColumns.entries p P e es Q) :=
  external_agrees (terminal_shape _ (entry_positive p P E es Q S)) (packet p P e es Q B)

def source {p q : Row} {es : List Entry} (R : Rel p q) (T : Packet q es) : Packet p es := by
  refine ⟨T.positivePrimitive,T.squarefreeRows,T.pairwiseRows,T.l*R.s,R.t*T.r,
    product_nonzero T.leftLive R.ns,product_nonzero R.nt T.rightLive,fun k=>?_⟩
  have H := (scale_coeff _ _ _).symm.trans ((T.identity k).trans (scale_coeff _ _ _))
  rw [scale_coeff,scale_coeff,slide T.l R.s,R.eq,switch T.l R.t,H,←slide]

private def mark {rs : List Row} (C : Each MasonBasisProperties.Compact rs)
    (S : ∀ r,r∈rs → StockSquarefree.Squarefree r) : Each Good rs :=
  match C with
  | .nil => .nil
  | .cons G T => .cons ⟨G,S _ (.head _)⟩ (mark T (fun r h=>S r (.tail _ h)))

def goods {q : Row} {es : List Entry} (Q : Packet q es) : Each Good (es.map Prod.snd) :=
  mark Q.positivePrimitive Q.squarefreeRows

/-- The right source is the actual raw polynomial q, not a hidden
    assumption that its stockless weighted product equals q literally. -/
theorem actual_external (p : Row) (P : Good p) {e : Nat} (E : 0<e) {q : Row} {es : List Entry}
    (Q : Packet q es) (H : ∀ x,x∈es → 0<x.1) :
    ∃ out : MasonCompactReport.Output (product (power p e) q),
      MasonCompactReport.compute (product (power p e) q)=some out ∧
      out.entries=tagResult (MasonWeightedColumns.entries p P e es (goods Q)) := by
  let C := goods Q
  let R : Rel q (taggedProduct es) :=
    ⟨Q.l,Q.r,Q.leftLive,Q.rightLive,fun k=>(scale_coeff _ _ _).symm.trans
      ((Q.identity k).trans (scale_coeff _ _ _))⟩
  let A := MasonBasisRestock.productRel (StockRosterTrace.reflexive (power p e)) R
  exact external_agrees (terminal_shape _ (entry_positive p P E es C H))
    (source A (packet p P e es C Q.pairwiseRows))

#print axioms positiveTags
#print axioms terminal_shape
#print axioms actual
#print axioms source
#print axioms actual_external
end CoefficientPole.MasonWeightedActual
