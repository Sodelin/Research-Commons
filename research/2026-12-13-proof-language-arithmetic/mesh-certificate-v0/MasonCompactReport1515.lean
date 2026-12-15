import MasonSignedContentReadout1515
import MasonSparseBasis1515
set_option autoImplicit false
namespace CoefficientPole.MasonCompactReport
open StockSparseBasis (Entry compact taggedProduct)
open MasonBasisProperties (Compact)
open MasonNestedPairwise (Each Pairwise)
open StockPolynomialPacking (Bezout)
open StockSquarefree (Squarefree)
open ListDegree (lastDegree coefficients)
open IntegerRowArithmetic (scale scale_coeff)
open MasonSignedContentReadout (signed)

private def filterEach {F : List Int → Type} (n : Nat) {ps : List (List Int)} (C : Each F ps) :
    Each F ((compact n ps).map Prod.snd) :=
  match C with
  | .nil => .nil
  | .cons (x:=p) H T => by
    unfold compact
    split
    · exact .cons H (filterEach (n+1) T)
    · exact filterEach (n+1) T

def filterPairs (n : Nat) {ps : List (List Int)} (C : Pairwise ps) :
    Pairwise ((compact n ps).map Prod.snd) :=
  match C with
  | .nil => .nil
  | .cons H T => by
    unfold compact
    split
    · exact .cons (filterEach (n+1) H) (filterPairs (n+1) T)
    · exact filterPairs (n+1) T

theorem bound (n : Nat) (ps : List (List Int)) :
    ∀ e,e∈compact n ps → n≤e.1 := by
  induction ps generalizing n with
  | nil => intro e h; cases h
  | cons p ps ih =>
    intro e h
    unfold compact at h
    split at h
    · cases h with
      | head => exact Nat.le_refl _
      | tail _ r => exact Nat.le_trans (Nat.le_succ _) (ih (n+1) _ r)
    · exact Nat.le_trans (Nat.le_succ _) (ih (n+1) _ h)

theorem order (n : Nat) (ps : List (List Int)) :
    List.Pairwise (fun (a b : Entry)=>a.1<b.1) (compact n ps) := by
  induction ps generalizing n with
  | nil => exact .nil
  | cons p ps ih =>
    unfold compact
    split
    · exact .cons (fun e h=>Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (bound (n+1) ps e h)) (ih (n+1))
    · exact ih (n+1)

theorem member (n : Nat) (ps : List (List Int)) :
    ∀ r,r∈compact n ps → r.2∈ps := by
  induction ps generalizing n with
  | nil => intro r h; cases h
  | cons p ps ih =>
    intro r h
    unfold compact at h
    split at h
    · cases h with
      | head => exact .head _
      | tail _ r => exact .tail _ (ih (n+1) _ r)
    · exact .tail _ (ih (n+1) _ h)

structure Output (p : List Int) where
  entries : List Entry
  ordered : List.Pairwise (fun (a b : Entry)=>a.1<b.1) entries
  positiveExponents : ∀ r,r∈entries → 0<r.1
  positiveRows : ∀ r,r∈entries → ∃ n,lastDegree r.2=some (n+1)
  squarefree : ∀ r,r∈entries → Squarefree r.2
  pairwise : Pairwise (entries.map Prod.snd)
  identity : ∀ k,coefficients p k=coefficients (scale (signed p) (taggedProduct entries)) k

def produce {p : List Int} (B : MasonRawMultiplicityBasis.Basis p)
    (h : MasonNormalizedBasis.compute p=some B) : Output p := by
  let S := MasonSignedContentReadout.package B h
  refine ⟨compact 1 B.rows,order 1 B.rows,
    fun r e=>bound 1 B.rows r e,?_,fun r e=>B.squarefree _ (member 1 B.rows r e),filterPairs 1 B.pairwise,?_⟩
  · obtain ⟨C⟩ := MasonBasisProperties.actual_compact h
    exact StockSparseBasis.positive_entries C 1
  · intro k
    obtain ⟨C⟩ := MasonBasisProperties.actual_compact h
    have v := S.identity k
    rw [scale_coeff,StockSparseBasis.compact_coeff C 1 k]
    exact v.trans (scale_coeff _ _ _)

def compute (p : List Int) : Option (Output p) :=
  match h : MasonNormalizedBasis.compute p with
  | none => none
  | some B => some (produce B h)

#print axioms filterPairs
#print axioms order
#print axioms produce
#print axioms compute
end CoefficientPole.MasonCompactReport
