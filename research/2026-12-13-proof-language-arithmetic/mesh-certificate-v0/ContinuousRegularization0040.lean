import GuardedQuotientClose0040
import CompletedPoleExtension0035
set_option autoImplicit false
namespace CoefficientPole.ContinuousRegularization0040
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open RelationalTail (Family Supply)
open MetricChart (Close)
open NamedContinuity (Center clip join)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateQuotientCongr0035 (TailAway)
open NamedLeadingBivariate0010 (suffix suffixControl)
open SymbolicLeadingReceipt0000 (stockSlot)
open SignedOrderCore PairArithmetic
variable {a b : Value} {X Y : Family}
local notation "Reg" => NamedLeadingBivariate0010.leading
local notation "Stock" => ReducedCompletionAgreement2330.raw

theorem atCenter (F : Value → Value → Value) (C : FiniteQuotientModulus.Control F a b)
    (H : Center a b X) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Close j (evaluate a b F X Y) (evaluate a b F X X) := by
  obtain ⟨m,P,T⟩ := ControlledCompletedPairs0030.atCenter C H J
  refine ⟨m,P,fun Y HY A => ?_⟩
  obtain ⟨i,I⟩ := T Y HY A
  exact ⟨i,fun u v U V => I u v (CompletedSuffixQuotient0030.lift U)
    (CompletedSuffixQuotient0030.lift V)⟩

/-- The regularized readout is continuous at its center over all completed
    inputs, including points where the original quotient has no domain. -/
theorem continuous (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) (j : Int) (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
        Close j (evaluate a b (Reg p q k) X Y) (Stock p (stockSlot q k) a b X) := by
  let G0 := suffix q k
  let F := fun (_ y : Value) => FiniteHornerModulus.eval y (coefficients p)
  have CF : FiniteQuotientModulus.Control F a b := (FiniteQuotientModulus.horner _).flip
  obtain ⟨L,LP,FB⟩ := CF.bound
  let c := 2*(2*n)
  have CP : 0<c := mulPos (positive 1) (mulPos (positive 1) N)
  have J2 : 0<2*j := mulPos (positive 1) J
  have J4 : 0<2*(2*j) := mulPos (positive 1) J2
  obtain ⟨d,D,DA⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O H
  obtain ⟨u,U,UF⟩ := atCenter F CF H (mulPos J4 CP)
  obtain ⟨v,V,VG⟩ := atCenter G0 (suffixControl q k) H (mulPos (mulPos J4 LP) (mulPos CP CP))
  let m := max d (max u v)
  have dm : d≤m := Int.le_max_left ..
  have um : u≤m := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have vm : v≤m := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  have AD : TailAway G0 a b X X c := by
    obtain ⟨i,I⟩ := DA X H (NamedContinuity.close_of_agree ⟨H.2.1,H.2.1⟩ D)
    exact ⟨i,fun v V => I v (CompletedSuffixQuotient0030.lift V)⟩
  obtain ⟨S,_,E⟩ := NamedLeadingTail0015.completion p q k N G O H
    (Y:=evaluate a b (Reg p q k) X X) (fun _ _ H => H)
  refine ⟨m,Int.lt_of_lt_of_le D dm,fun Y CY C => ?_⟩
  obtain ⟨i,I⟩ := DA Y CY (clip D dm C)
  have AY : TailAway G0 a b X Y c := ⟨i,fun v V => I v (CompletedSuffixQuotient0030.lift V)⟩
  have P0 : Close (2*j) (evaluate a b (Reg p q k) X Y) (evaluate a b (Reg p q k) X X) := by
    exact GuardedQuotientClose0040.compare FB CP J2 AY AD
      (UF Y CY (clip U um C)) (VG Y CY (clip V vm C))
  exact join S P0 (NamedContinuity.close_of_agree E J2)

#print axioms continuous
end CoefficientPole.ContinuousRegularization0040
