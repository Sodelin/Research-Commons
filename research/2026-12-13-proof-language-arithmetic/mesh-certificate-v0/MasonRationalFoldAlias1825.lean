import MasonRationalLcmFold1825
import MasonGeneralRationalAlias1740
set_option autoImplicit false
namespace CoefficientPole.MasonRationalFoldAlias
open MasonGeneralRationalABC (Row)
open MasonGeneralRationalAlias (RowSame)
open MasonLiteralRationalLcm (QDiv toStocked fromStocked)
open MasonRationalLcmFold (compute universal live_iff monic_if_all_live)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients lastDegree last_spec last_exact)
open MasonActualLayers (moveDivisor)
open MasonStripScale (flip)

def aliasDivisor {p q m : Row} (E : RowSame p q) (D : QDiv p m) : QDiv q m :=
  fromStocked (moveDivisor ⟨q.den,p.den,q.live,p.live,E⟩ (toStocked D))

theorem reverse {p q : Row} (E : RowSame p q) : RowSame q p := fun k=>(E k).symm

abbrev Covers (xs ys : List Row) : Prop := ∀ p,p∈xs → ∃ q,q∈ys ∧ RowSame p q

theorem covered {xs ys : List Row} (R : Covers xs ys) :
    Nonempty (QDiv (compute xs).row (compute ys).row) := by
  apply (universal xs (compute ys).row).mpr
  intro p h
  obtain ⟨q,f,E⟩ := R p h
  obtain ⟨D⟩ := ((universal ys (compute ys).row).mp
    ((MasonRationalLcmFold.exact ys (compute ys).row).mpr ⟨(compute ys).upper⟩)) q f
  exact ⟨aliasDivisor (reverse E) D⟩

private theorem zero_of {p : List Int} (H : lastDegree p=none) : ∀ k,coefficients p k=0 := by
  have E := last_spec p
  rw [H] at E
  exact E

theorem same {xs ys : List Row} (R : Covers xs ys) (S : Covers ys xs) :
    RowSame (compute xs).row (compute ys).row := by
  obtain ⟨A⟩ := covered R
  obtain ⟨B⟩ := covered S
  let P := (compute xs).row
  let Q := (compute ys).row
  change RowSame P Q
  cases h : lastDegree P.num with
  | none =>
    have p := zero_of h
    have q := MasonStockLcm.zeroImage p (toStocked A)
    intro k
    rw [p k,q k,Int.mul_zero,Int.mul_zero]
  | some i =>
    cases j : lastDegree Q.num with
    | none =>
      have q := zero_of j
      have p := MasonStockLcm.zeroImage q (toStocked B)
      intro k
      rw [p k,q k,Int.mul_zero,Int.mul_zero]
    | some k =>
      have PH : Live P.num := ⟨i,((last_exact _ _).mp h).2⟩
      have QH : Live Q.num := ⟨k,((last_exact _ _).mp j).2⟩
      obtain ⟨i',X,Aeq,_⟩ := monic_if_all_live xs ((live_iff xs).mp PH)
      obtain ⟨k',Y,Beq,_⟩ := monic_if_all_live ys ((live_iff ys).mp QH)
      have E := MasonActualCanonicalLcm.sameStock (toStocked A) (toStocked B) PH QH
      intro l
      exact ((congrArg (fun z=>z*coefficients P.num l) Beq).symm.trans
        ((MasonRawRationalLcm.monicCross E ((last_exact _ _).mp X) ((last_exact _ _).mp Y) l).trans
        (congrArg (fun z=>z*coefficients Q.num l) Aeq)))

#print axioms covered
#print axioms same
end CoefficientPole.MasonRationalFoldAlias
