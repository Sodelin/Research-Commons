import ReducedCompletionAgreement2330
import ResidualNumeratorApart2330
import ReducedPoleGrowth2330
import GeneratedRootCoverage2310
set_option autoImplicit false
namespace CoefficientPole.ActualQuotientSingularity2330
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients)
open NamedRootUniquenessInterface2225 (RootAt)
open RationalReduction2325 (residualNum residualDen)
open RelationalTail (Supply Late Family)
open NamedContinuity (Center)
open ReducedCompletionAgreement2330 (punctured reduced)
open ReducedPoleGrowth2330 (Beyond PuncturedInputSupply)

theorem inputSupply (q : Row) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (C : Center a b X) :
    PuncturedInputSupply q a b X := by
  obtain ⟨_,_,⟨P⟩⟩ := GeneratedRootCoverage2310.finiteWhenNonzero q a b (SignedOrderCore.weak AB) Q
  exact ReducedPoleGrowth2330.suppliedByPanel P AB C

theorem originalSupply (p q : Row) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family} (C : Center a b X) :
    Supply (punctured p q a b X) := by
  intro n
  obtain ⟨x,I,T,V⟩ := inputSupply q Q AB C n
  exact ⟨_,n,Nat.le_refl _,x,I,T,V,rfl⟩

/-- Absolute divergence of the ORIGINAL quotient on its defined rational
    readings. Quantified over all sufficiently close punctured readings,
    with actual availability proved at every precision. -/
theorem actualPole {p q : Row} (R : RationalReduction2325.Result p q)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (D : RootAt (residualDen R) a b X) :
    Supply (punctured p q a b X) ∧
      ∀ M : Int, ∃ n, ∀ v, Late (punctured p q a b X) n v → Beyond M v := by
  refine ⟨originalSupply p q Q AB D.1,?_⟩
  intro M
  obtain ⟨k,K,F⟩ := ResidualNumeratorApart2330.simultaneous R (SignedOrderCore.weak AB) D
  let m := max M 1
  have P : 0<m := Int.lt_of_lt_of_le (by decide) (Int.le_max_right ..)
  obtain ⟨i,I⟩ := F (m*k) (Int.mul_pos P K)
  refine ⟨i,?_⟩
  rintro _ ⟨j,J,x,W,C,V,rfl⟩
  have N : (read (residualDen R) x).v≠0 := by
    intro Z
    have A := (MasonSupportZero.zeroRecode (RationalReduction2325.exactRead R x).2).mpr
      (show (read R.common x).v*(read (residualDen R) x).v=0 by rw [Z,Int.mul_zero])
    exact V A
  have T := I j J x W C
  have G := ReducedPoleGrowth2330.growth P K T.1 T.2 N
  have S := CubicTiltFTC.prod (MasonGuardPacket.readPacket p x)
    (WindowPacket.inv_same (MasonGuardPacket.readPacket q x))
  have E := AdjacentSplice.same_trans S (RationalCancellationRead2330.rawAgreement R x V)
  exact Int.lt_of_le_of_lt
    (Int.mul_le_mul_of_nonneg_right (Int.le_max_left ..) (Int.le_of_lt
      (QuotientPacket.val (coefficients p) (coefficients q) x).pos))
    (RationalCancellationRead2330.magnitudeTransport E G)

theorem removableExtension {p q : Row} (R : RationalReduction2325.Result p q)
    (Q : IntegerPseudoEuclid.Live q.num) {a b : Value} (AB : CutAudit.lt a b)
    {X : Family} (C : Center a b X) {k : Int} (K : 0<k)
    (G : BernsteinLocalMargin2140.NamedAway (residualDen R) a b k) :
    Supply (punctured p q a b X) ∧
      NamedGraph.Agree (punctured p q a b X) (reduced R a b X) :=
  ReducedCompletionAgreement2330.puncturedExtension R (originalSupply p q Q AB C) K G C

#print axioms inputSupply
#print axioms actualPole
#print axioms removableExtension
end CoefficientPole.ActualQuotientSingularity2330
