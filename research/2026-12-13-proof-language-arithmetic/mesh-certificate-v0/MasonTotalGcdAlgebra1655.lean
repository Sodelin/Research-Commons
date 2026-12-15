import MasonTotalLcmAlgebra1655
set_option autoImplicit false
namespace CoefficientPole.MasonTotalGcdAlgebra
open MasonIntegralGcdTotal (compute associate trans alias)
open MasonTotalLcmAlgebra (Normalized equivalent)
open MasonGaussSigned (PosLead)
open SignedOrderCore
open MasonContentDivisibilities (actualGoods actualRows)
open MasonOuterWeights MasonOverlapMeetJoin MasonOverlapCanonical
open MasonCompactReport (Output)
open MasonIntegralBoundary (Integral)
open ListDegree (coefficients lastDegree last_exact last_spec)
open StockPolynomialContent (content content_live)

abbrev gcd (p q : List Int) := (compute p q).row

def meet_leading {p q : List Int} {A : Output p} {B : Output q}
    (P : MasonCompactReport.compute p=some A) (Q : MasonCompactReport.compute q=some B) :
    PosLead (MasonIntegralCanonicalGcd.compute P Q).row := by
  let T := MasonOuterOverlap.compile (actualGoods P) (actualGoods Q) A.pairwise B.pairwise
  let M := meet (pairs T.trace (fromEntries A.entries) (fromEntries B.entries))
  have S := (packet (entries M) ((rows_exact M).symm ▸ T.good)
    ((rows_exact M).symm ▸ T.separated)).positivePrimitive
  apply MasonIntegralCanonicalLcm.scaleLead (MasonIntegralCanonicalLcm.taggedLead _ S)
  apply Int.ofNat_lt.mpr
  apply Nat.pos_of_ne_zero
  intro e
  let C := MasonIntegralCanonicalGcd.compute P Q
  exact content_live C.live (C.content_exact.trans e)

theorem associate_normalized (p : List Int) : Normalized (associate p).row := by
  unfold associate
  split
  · rename_i e
    have h := last_spec p
    rw [e] at h
    exact .inl h
  · rename_i i e
    split
    · rename_i z
      exact .inr ⟨⟨i,(last_exact _ _).mp e,z⟩⟩
    · rename_i z
      have d := (last_exact _ _).mp e
      obtain ⟨m,he⟩ := Int.le.dest_sub (order z)
      rw [Int.zero_sub] at he
      have neg : 0 < -(coefficients p i) := by
        rw [he]
        cases m with
        | zero => exact False.elim (d.2 (by rw [←Int.neg_neg (coefficients p i), he]; rfl))
        | succ m => exact positive m
      refine .inr ⟨⟨i,(FiniteFactorDegrees.scale_degree _ (by decide) _ _).mpr d,?_⟩⟩
      rw [IntegerRowArithmetic.scale_coeff,Int.neg_mul,Int.one_mul]
      exact neg

theorem normalized (p q : List Int) : Normalized (gcd p q) := by
  unfold gcd compute
  split
  · exact .inl (fun _=>rfl)
  · exact associate_normalized p
  · exact associate_normalized q
  · rename_i A B P Q
    exact .inr ⟨meet_leading P Q⟩

theorem assoc (p q r : List Int) (k : Nat) : coefficients (gcd (gcd p q) r) k=coefficients (gcd p (gcd q r)) k := by
  let A := compute p q
  let B := compute q r
  let L := compute A.row r
  let R := compute p B.row
  have intoRight : Integral L.row R.row :=
    R.greatest (trans L.left A.left) (B.greatest (trans L.left A.right) L.right)
  have intoLeft : Integral R.row L.row :=
    L.greatest (A.greatest R.left (trans R.right B.left)) (trans R.right B.right)
  exact equivalent (normalized A.row r) (normalized p B.row) intoRight intoLeft k

theorem comm (p q : List Int) (k : Nat) : coefficients (gcd p q) k=coefficients (gcd q p) k :=
  equivalent (normalized p q) (normalized q p)
    ((compute q p).greatest (compute p q).right (compute p q).left)
    ((compute p q).greatest (compute q p).right (compute q p).left) k

theorem gcd_absorbs_lcm (p q : List Int) (k : Nat) :
    coefficients (gcd p (MasonTotalLcmAlgebra.lcm p q)) k=coefficients (associate p).row k := by
  let L := MasonIntegralLcmTotal.compute p q
  let G := compute p L.row
  let P := associate p
  exact equivalent (normalized p L.row) (associate_normalized p)
    (trans G.left P.forward)
    (G.greatest P.backward (trans P.backward L.left)) k

theorem gcd_idempotent (p : List Int) (k : Nat) :
    coefficients (gcd p p) k=coefficients (associate p).row k := by
  let G := compute p p
  let P := associate p
  exact equivalent (normalized p p) (associate_normalized p)
    (trans G.left P.forward) (G.greatest P.backward P.backward) k

#print axioms gcd_absorbs_lcm
#print axioms gcd_idempotent
#print axioms meet_leading
#print axioms associate_normalized
#print axioms normalized
#print axioms assoc
#print axioms comm
end CoefficientPole.MasonTotalGcdAlgebra
