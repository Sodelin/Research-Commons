import MasonWeightedColumns1615
set_option autoImplicit false
namespace CoefficientPole.MasonWeightedPacket
open MasonSingleAcrossRoster (Row Good)
open MasonNestedPairwise (Each Pairwise)
open MasonTagCoalesce (Atom coalesce coalesceAtoms coalescePairs exact_eval)
open MasonOverlapCompiler (stripUnits stripEach stripPairs strip_eval)
open StockSparseBasis (Entry taggedProduct)
open ListDegree (last_exact coefficients diffList)
open IntegerRowArithmetic (product scale_coeff eval_identifies)
open PolynomialPowerWronskian (power)

def tagResult (es : List Entry) : List Entry := stripUnits (coalesce es)

private theorem squarefree {es : List Row} (A : Each Atom es) : ∀ r,r∈es → StockSquarefree.Squarefree r := by
  induction A with
  | nil => intro r h; cases h
  | cons a t ih =>
    intro r h
    cases h with
    | head => exact StockSquarefree.clean_guard a.sf
    | tail _ e => exact ih r e

def packet (p : Row) (P : Good p) (e : Nat) (es : List Entry)
    (Q : Each Good (es.map Prod.snd)) (A : Pairwise (es.map Prod.snd)) :
    MasonExternalSparse.Packet (product (power p e) (taggedProduct es))
      (tagResult (MasonWeightedColumns.entries p P e es Q)) := by
  let S := MasonWeightedColumns.entries p P e es Q
  let U := MasonWeightedColumns.pairwise p P e es Q A
  let G : Each Atom (S.map Prod.snd) :=
    (MasonWeightedColumns.goodEntries p P e es Q).changePred
      (fun {r} a=>⟨a.normal,IntegerPseudoEuclid.constant_bezout r (diffList r) ((last_exact _ _).mp a.squarefree)⟩)
  let C := coalesceAtoms G U
  let V := stripEach C
  refine ⟨V.changePred (fun r=>r.canonical),squarefree V,stripPairs (coalescePairs U),
    1,1,by decide,by decide,fun k=>?_⟩
  rw [scale_coeff,scale_coeff,Int.one_mul,Int.one_mul]
  have t := eval_identifies _ _ (fun x=>(strip_eval C x).trans (exact_eval S x)) k
  exact (MasonWeightedColumns.exact_coeff p P e es Q k).symm.trans t.symm

#print axioms packet
end CoefficientPole.MasonWeightedPacket
