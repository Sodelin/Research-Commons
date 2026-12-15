import MasonCheckedBasisAdapter1535
set_option autoImplicit false
namespace CoefficientPole.MasonExternalSparse
open MasonRawMultiplicityBasis (Basis powers)
open MasonNestedPairwise (Each Pairwise)
open MasonBasisProperties (Compact)
open StockPolynomialPacking (Bezout)
open StockSquarefree (Squarefree)
open StockSparseBasis (Entry compact taggedProduct)
open StockSparsePadding (Slots Shape pad shape_cert pad_gap pad_fill erases_padding)
open ListDegree (last_exact coefficients diffList)
open IntegerRowArithmetic
open IntegerSynthetic (eval)
open MasonIndependentCanonicalClient (actual_unique)

private def unitCompact : Compact [1] :=
  ⟨0,(last_exact _ _).mp rfl,rfl,by decide,rfl⟩

private def unitLeft (p : List Int) : Bezout [1] p :=
  ⟨1,by decide,[1],[],by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval]
    change (1+x*0)*(1+x*0)+eval x p*0=1+x*0
    rw [Int.mul_zero,Int.add_zero,Int.mul_zero,Int.add_zero,Int.one_mul]⟩

private def unitAll (ps : List (List Int)) : Each (Bezout [1] ·) ps :=
  match ps with
  | [] => .nil
  | p::ps => .cons (unitLeft p) (unitAll ps)

private def fillEach {F : List Int → Type} (U : F [1])
    {n len : Nat} {es : List Entry} (T : Slots n len es)
    (E : Each F (es.map Prod.snd)) : Each F (pad n len es) :=
  match T with
  | .done _ => .nil
  | .gap A => by
    rw [pad_gap A]
    exact .cons U (fillEach U A E)
  | .fill _ A => by
    rw [pad_fill]
    cases E with
    | cons H t => exact .cons H (fillEach U A t)

def pairs {n len : Nat} {es : List Entry} (T : Slots n len es)
    (P : Pairwise (es.map Prod.snd)) : Pairwise (pad n len es) :=
  match T with
  | .done _ => .nil
  | .gap A => by
    rw [pad_gap A]
    exact .cons (unitAll _) (pairs A P)
  | .fill _ A => by
    rw [pad_fill]
    cases P with
    | cons H t => exact .cons (fillEach (RationalLinearBezout.swap (unitLeft _)) A H) (pairs A t)

theorem squarefree {n len : Nat} {es : List Entry} (T : Slots n len es)
    (S : ∀ p,p∈es.map Prod.snd → Squarefree p) : ∀ p,p∈pad n len es → Squarefree p := by
  induction T with
  | done => intro p h; cases h
  | gap A ih =>
    rw [pad_gap A]
    intro p h
    cases h with
    | head => exact StockSquarefree.clean_guard StockPowerInventory.base.coprime
    | tail _ h => exact ih S p h
  | fill _ A ih =>
    rw [pad_fill]
    intro p h
    cases h with
    | head => exact S _ (.head _)
    | tail _ h => exact ih (fun p e=>S p (.tail _ e)) p h

structure Packet (p : List Int) (entries : List Entry) where
  positivePrimitive : Each Compact (entries.map Prod.snd)
  squarefreeRows : ∀ q,q∈entries.map Prod.snd → Squarefree q
  pairwiseRows : Pairwise (entries.map Prod.snd)
  l : Int
  r : Int
  leftLive : l≠0
  rightLive : r≠0
  identity : ∀ k,coefficients (scale l p) k=coefficients (scale r (taggedProduct entries)) k

def toDense {p : List Int} {entries : List Entry} {len : Nat}
    (T : Slots 1 len entries) (P : Packet p entries) : Basis p := by
  let C := fillEach unitCompact T P.positivePrimitive
  refine ⟨pad 1 len entries,squarefree T P.squarefreeRows,pairs T P.pairwiseRows,
    P.l,P.r,P.leftLive,P.rightLive,?_⟩
  intro k
  have e := StockSparseBasis.compact_coeff C 1 k
  rw [erases_padding T] at e
  rw [scale_coeff,scale_coeff]
  exact ((scale_coeff _ _ _).symm.trans (P.identity k)).trans
    ((scale_coeff _ _ _).trans (congrArg (P.r*·) e))

def dense_compact {p : List Int} {entries : List Entry} {len : Nat}
    (T : Slots 1 len entries) (P : Packet p entries) :
    Each Compact (toDense T P).rows :=
  fillEach unitCompact T P.positivePrimitive

/-- An independently supplied sparse certificate with explicit ordinary
    shape is accepted by the actual raw compiler with exactly those tags. -/
theorem external_agrees {p : List Int} {entries : List Entry} {len : Nat}
    (S : Shape 1 len entries) (P : Packet p entries) :
    ∃ out : MasonCompactReport.Output p,
      MasonCompactReport.compute p=some out ∧ out.entries=entries := by
  obtain ⟨T⟩ := shape_cert S
  obtain ⟨out,h,e⟩ := actual_unique (toDense T P) (dense_compact T P)
  exact ⟨out,h,e.trans (erases_padding T)⟩

/-- A checkable sparse packet recovers an actual normalized dense basis
    over any declared span admitting its positive ordered tags. -/
theorem reconstructs {p : List Int} {entries : List Entry} {len : Nat}
    (S : Shape 1 len entries) (P : Packet p entries) :
    ∃ B : Basis p, B.rows=pad 1 len entries ∧ Nonempty (Each Compact B.rows) ∧ compact 1 B.rows=entries := by
  obtain ⟨T⟩ := shape_cert S
  exact ⟨toDense T P,rfl,⟨dense_compact T P⟩,erases_padding T⟩

#print axioms pairs
#print axioms squarefree
#print axioms toDense
#print axioms external_agrees
#print axioms reconstructs
end CoefficientPole.MasonExternalSparse

