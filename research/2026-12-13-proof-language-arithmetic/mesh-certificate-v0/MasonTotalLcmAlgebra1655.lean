import MasonIntegralLcmAgreement1650
import MasonTotalLcmMeasures1650
set_option autoImplicit false
namespace CoefficientPole.MasonTotalLcmAlgebra
open MasonIntegralLcmTotal (compute zeroMultiple)
open MasonIntegralGcdTotal (trans alias)
open ListDegree (coefficients lastDegree last_exact last_spec)
open StockPolynomialContent (content content_live)
open MasonGaussSigned (PosLead)
open MasonIntegralBoundary (Integral)
open IntegerPseudoEuclid (Live)

abbrev lcm (p q : List Int) : List Int := (compute p q).row
abbrev Normalized (p : List Int) : Prop :=
  (∀ k,coefficients p k=0) ∨ Nonempty (PosLead p)

theorem live_lead {p q : List Int} (P : Live p) (Q : Live q) :
    Nonempty (PosLead (MasonIntegralLcm.compute P Q).row) := by
  let C := MasonIntegralLcm.compute P Q
  let Z := MasonNormalizedBasis.canonicalRow _ (MasonActualCanonicalLcm.raw_live P Q)
  have Zp : PosLead Z.row := ⟨Z.index,Z.degree,Z.positive⟩
  have H : 0 < (Int.ofNat (Nat.lcm (content p) (content q)) : Int) := by
    apply Int.ofNat_lt.mpr
    apply Nat.pos_of_ne_zero
    intro z
    exact (content_live C.live) (C.content_exact.trans z)
  exact ⟨MasonIntegralCanonicalLcm.scaleLead Zp H⟩

theorem normalized (p q : List Int) : Normalized (lcm p q) := by
  unfold lcm compute
  split
  · exact .inl (fun _=>rfl)
  · rename_i i E
    split
    · exact .inl (fun _=>rfl)
    · rename_i j F
      exact .inr (live_lead ⟨i,((last_exact _ _).mp E).2⟩ ⟨j,((last_exact _ _).mp F).2⟩)

private theorem contentDvd {p q : List Int} (H : Integral p q) : content p ∣ content q :=
  ⟨content H.q,(MasonGaussClose.content_alias H.exact).trans (MasonGaussActual.content_mul p H.q)⟩

/-- Mutual literal integer divisibility determines the coefficients of
    normalized rows. Positive leading sign kills the only unit ambiguity;
    padding-zero aliases are not identified as literal lists. -/
theorem equivalent {p q : List Int} (P : Normalized p) (Q : Normalized q)
    (L : Integral p q) (R : Integral q p) (k : Nat) : coefficients p k=coefficients q k := by
  cases P with
  | inl z => exact (z k).trans ((zeroMultiple z L k).symm)
  | inr a =>
    cases Q with
    | inl z => exact (zeroMultiple z R k).trans (z k).symm
    | inr b =>
      obtain ⟨A⟩ := a
      obtain ⟨B⟩ := b
      have H := MasonActualCanonicalLcm.sameStock
        (StockPolynomialPacking.lift L) (StockPolynomialPacking.lift R)
        ⟨A.n,A.deg.2⟩ ⟨B.n,B.deg.2⟩
      exact MasonIntegralLcmAgreement.coefficient_unique A B
        (Nat.dvd_antisymm (contentDvd L) (contentDvd R)) H k

theorem comm (p q : List Int) (k : Nat) : coefficients (lcm p q) k=coefficients (lcm q p) k :=
  equivalent (normalized p q) (normalized q p)
    ((compute p q).least (compute q p).right (compute q p).left)
    ((compute q p).least (compute p q).right (compute p q).left) k

/-- Both nestings are synthesized from the actual total algorithm,
    including arbitrary zero spellings. No equality of intermediate
    Euclidean receipts or scalar stocks is needed. -/
theorem assoc (p q r : List Int) (k : Nat) : coefficients (lcm (lcm p q) r) k=coefficients (lcm p (lcm q r)) k := by
  let A := compute p q
  let B := compute q r
  let L := compute A.row r
  let R := compute p B.row
  have intoRight : Integral L.row R.row :=
    L.least (A.least R.left (trans B.left R.right)) (trans B.right R.right)
  have intoLeft : Integral R.row L.row :=
    R.least (trans A.left L.left) (B.least (trans A.right L.left) L.right)
  exact equivalent (normalized A.row r) (normalized p B.row) intoRight intoLeft k

theorem recode {p q r s : List Int}
    (A : ∀ k,coefficients p k=coefficients q k) (B : ∀ k,coefficients r k=coefficients s k) (k : Nat) :
    coefficients (lcm p r) k=coefficients (lcm q s) k := by
  let L := compute p r
  let R := compute q s
  exact equivalent (normalized p r) (normalized q s)
    (L.least (trans (alias (fun k=>(A k).symm)) R.left) (trans (alias (fun k=>(B k).symm)) R.right))
    (R.least (trans (alias A) L.left) (trans (alias B) L.right)) k

#print axioms live_lead
#print axioms normalized
#print axioms equivalent
#print axioms comm
#print axioms assoc
#print axioms recode
end CoefficientPole.MasonTotalLcmAlgebra
