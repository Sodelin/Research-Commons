import MasonRationalGcdFold1830
import MasonRationalFoldAlias1825
import MasonGeneralRationalAlias1740
set_option autoImplicit false
namespace CoefficientPole.MasonRationalGcdAlias
open MasonGeneralRationalABC (Row)
open MasonGeneralRationalAlias (RowSame)
open MasonLiteralRationalLcm (QDiv toStocked fromStocked)
open MasonRationalGcdFold (compute universal foldMonicOrZero)
open MasonRationalFoldAlias (Covers reverse)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients lastDegree last_spec last_exact)
def aliasTarget {p q m : Row} (E : RowSame p q) (D : QDiv m p) : QDiv m q :=
  fromStocked (MasonStripScale.move ⟨q.den,p.den,q.live,p.live,E⟩ (toStocked D))

theorem covered {xs ys : List Row} (R : Covers xs ys) :
    Nonempty (QDiv (compute ys).row (compute xs).row) := by
  apply (universal xs (compute ys).row).mpr
  intro p h
  obtain ⟨q,f,E⟩ := R p h
  obtain ⟨D⟩ := (MasonRationalGcdFold.receipts_members _ ys).mp ⟨(compute ys).lower⟩ q f
  exact ⟨aliasTarget (reverse E) D⟩

private theorem monic_live (xs : List Row) (H : Live (compute xs).row.num) :
    ∃ k,lastDegree (compute xs).row.num=some k ∧
      coefficients (compute xs).row.num k=(compute xs).row.den ∧ 0<(compute xs).row.den := by
  cases foldMonicOrZero xs with
  | inr M => exact M
  | inl Z =>
    rw [Z] at H
    obtain ⟨k,F⟩ := H
    exact False.elim (F rfl)

private theorem zero_of {p : List Int} (H : lastDegree p=none) : ∀ k,coefficients p k=0 := by
  have E := last_spec p
  rw [H] at E
  exact E

theorem same {xs ys : List Row} (R : Covers xs ys) (S : Covers ys xs) :
    RowSame (compute xs).row (compute ys).row := by
  obtain ⟨A⟩ := covered S
  obtain ⟨B⟩ := covered R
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
      obtain ⟨i',X,Aeq,_⟩ := monic_live xs PH
      obtain ⟨k',Y,Beq,_⟩ := monic_live ys QH
      have E := MasonActualCanonicalLcm.sameStock (toStocked A) (toStocked B) PH QH
      intro l
      exact ((congrArg (fun z=>z*coefficients P.num l) Beq).symm.trans
        ((MasonRawRationalLcm.monicCross E ((last_exact _ _).mp X) ((last_exact _ _).mp Y) l).trans
        (congrArg (fun z=>z*coefficients Q.num l) Aeq)))

#print axioms covered
#print axioms same
end CoefficientPole.MasonRationalGcdAlias
