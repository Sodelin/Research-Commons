import MasonCommonFactorAlias1755
set_option autoImplicit false
namespace CoefficientPole.MasonNegativeInventory
open MasonCompactReport (Output compute)
open MasonSparseRejectWitness (Shared produce)
open MasonStripScale (Rel flip)
open ListDegree (coefficients lastDegree last_exact)
open IntegerPseudoEuclid (Live)
open StockSparseBasis (Entry taggedProduct)
open StockPolynomialPacking (Divides)
open IntegerRowArithmetic (product scale_coeff)
open MasonIntegralBoundary (Integral)
open IntegerDegree (Degree)

def roster {p q : List Int} (F : Shared p q) : {O : Output F.row // compute F.row=some O} :=
  MasonCompactDomain.verified ⟨F.degree,F.exact.2⟩

abbrev entries {p q : List Int} (F : Shared p q) : List Entry := (roster F).1.entries

theorem hasFactor {p q : List Int} (F : Shared p q) : entries F≠[] := by
  intro E
  have D : lastDegree F.row=some 0 := (MasonCompactDomain.empty_iff_constant (roster F).2).mp E
  have K := (last_exact _ _).mpr F.exact
  have eq := Option.some.inj (K.symm.trans D)
  exact Nat.not_lt_zero 0 (eq ▸ F.positive)

theorem stable {p q p' q' : List Int}
    (R : Rel p p') (S : Rel q q') (P : Live p) (Q : Live q) (P' : Live p') (Q' : Live q')
    (H : MasonSparseUnitGuard.test p q=false) (J : MasonSparseUnitGuard.test p' q'=false) :
    entries (produce P Q H)=entries (produce P' Q' J) := by
  let U := roster (produce P Q H)
  let V := roster (produce P' Q' J)
  exact MasonReportAlgebra.congr_entries (flip (MasonCompactRecode.coefficientsAlias
    (MasonCommonFactorAlias.negative_coeff R S P Q P' Q' H J))) U.2 V.2

theorem rational {T U : MasonGeneralRationalABC.Triple} (E : MasonGeneralRationalAlias.Same T U)
    (P : Live T.a.num) (Q : Live T.b.num) (P' : Live U.a.num) (Q' : Live U.b.num)
    (H : MasonSparseUnitGuard.test T.a.num T.b.num=false) (J : MasonSparseUnitGuard.test U.a.num U.b.num=false) :
    entries (produce P Q H)=entries (produce P' Q' J) :=
  stable (MasonRationalRejectCategory.numeratorRel E.a) (MasonRationalRejectCategory.numeratorRel E.b) P Q P' Q' H J

abbrev rank (e : Entry) : Nat := (lastDegree e.2).getD 0

/-- Minimum reported block degree, retaining the first encountered
    entry on ties. Blocks need not be irreducible. -/
def pick (seed : Entry) : List Entry → Entry
  | [] => seed
  | e::es => pick (if rank e < rank seed then e else seed) es

private theorem insertSecond {x a b : Entry} {es : List Entry} (H : x∈a::es) : x∈a::b::es := by
  cases H with
  | head => exact .head _
  | tail _ t => exact .tail _ (.tail _ t)

theorem pick_mem (seed : Entry) (es : List Entry) : pick seed es∈seed::es := by
  induction es generalizing seed with
  | nil => exact .head _
  | cons e es ih =>
    change pick (if rank e<rank seed then e else seed) es∈seed::e::es
    by_cases h : rank e<rank seed
    · rw [if_pos h]
      exact .tail _ (ih e)
    · rw [if_neg h]
      exact insertSecond (ih seed)

theorem pick_le (seed : Entry) (es : List Entry) :
    ∀ r,r∈seed::es → rank (pick seed es)≤rank r := by
  induction es generalizing seed with
  | nil =>
    intro r h
    cases h with
    | head => exact Nat.le_refl _
    | tail _ t => cases t
  | cons e es ih =>
    intro r hr
    change rank (pick (if rank e<rank seed then e else seed) es)≤rank r
    by_cases h : rank e<rank seed
    · rw [if_pos h]
      cases hr with
      | head => exact Nat.le_trans (ih e e (.head _)) (Nat.le_of_lt h)
      | tail _ t => exact ih e _ t
    · rw [if_neg h]
      cases hr with
      | head => exact ih seed seed (.head _)
      | tail _ t =>
        cases t with
        | head => exact Nat.le_trans (ih seed seed (.head _)) (Nat.le_of_not_gt h)
        | tail _ t => exact ih seed _ (.tail _ t)

def chosen (es : List Entry) : Option Entry :=
  match es with
  | [] => none
  | e::es => some (pick e es)

theorem chosen_stable {p q p' q' : List Int}
    (R : Rel p p') (S : Rel q q') (P : Live p) (Q : Live q) (P' : Live p') (Q' : Live q')
    (H : MasonSparseUnitGuard.test p q=false) (J : MasonSparseUnitGuard.test p' q'=false) :
    chosen (entries (produce P Q H))=chosen (entries (produce P' Q' J)) :=
  congrArg chosen (stable R S P Q P' Q' H J)

#print axioms stable
#print axioms rational
#print axioms pick_mem
#print axioms pick_le
#print axioms chosen_stable
end CoefficientPole.MasonNegativeInventory
