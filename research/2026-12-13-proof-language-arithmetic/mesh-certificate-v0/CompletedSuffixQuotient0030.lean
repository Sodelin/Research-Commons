import ControlledCompletedPairs0030
import NamedBivariateGuard0030
set_option autoImplicit false
namespace CoefficientPole.CompletedSuffixQuotient0030
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open FiniteHornerModulus (eval)
open RelationalTail (Family Late Supply Cauchy)
open NamedContinuity (Center)
open MetricChart (Close)
open RationalProgram (Away)
open NamedLeadingBivariate0010 (suffix suffixControl leading)
open NamedBivariatePolynomial0030 (evaluate)
open JointTailTransfer (paired)
open SymbolicLeadingReceipt0000 (stockSlot)

theorem lift {a b : Value} {X Y : Family} {F : Value → Value → Value} {i : Nat} {v : Value}
    (H : Late (evaluate a b F X Y) i v) :
    Late (paired F (NamedJointQuotient.pin a b X) (NamedJointQuotient.pin a b Y)) i v := by
  obtain ⟨n,N,x,y,WX,WY,CX,CY,rfl⟩ := H
  exact ⟨n,N,x,y,⟨n,Nat.le_refl _,x,WX,CX,rfl⟩,⟨n,Nat.le_refl _,y,WY,CY,rfl⟩,rfl⟩

/-- The regularized quotient has a completed value for every sufficiently
    nearby completed input. Only its suffix needs a nonzero guard. -/
theorem regularized (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Supply (evaluate a b (NamedLeadingBivariate0010.leading p q k) X Y) ∧ Cauchy (evaluate a b (NamedLeadingBivariate0010.leading p q k) X Y) := by
  obtain ⟨m,M,T⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O H
  have P : 0<2*(2*n) := SignedOrderCore.mulPos (SignedOrderCore.positive 1)
    (SignedOrderCore.mulPos (SignedOrderCore.positive 1) N)
  refine ⟨m,M,fun Y HY C => ?_⟩
  obtain ⟨i,I⟩ := T Y HY C
  exact NamedBivariateGuard0030.completion O H HY
    (FiniteQuotientModulus.horner (coefficients p)).flip (suffixControl q k)
    P ⟨i,fun v V => I v (lift V)⟩

#print axioms regularized
end CoefficientPole.CompletedSuffixQuotient0030
