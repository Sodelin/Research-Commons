import NamedRegularizedDerivative0045
import NamedNextCoefficient0040
set_option autoImplicit false
namespace CoefficientPole.NamedDerivativePackage0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center clip)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (Agree)
open MetricChart (Close)
open NamedRegularizedDerivative0045 (value divided)
open SymbolicResidual0015 (disp)
open NamedBivariatePolynomial0030 (evaluate)
open SymbolicLeadingReceipt0000 (stockSlot)

/-- A completed first-order certificate: the rate name is supplied and
    Cauchy, factors the independently sampled increment exactly, and tends
    to its diagonal derivative name. No inverse displacement is used. -/
theorem firstOrder (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    Supply (divided p q l k a b X X) ∧ Cauchy (divided p q l k a b X X) ∧
    ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Supply (divided p q l k a b X Y) ∧ Cauchy (divided p q l k a b X Y) ∧
      Agree (PrimitiveIncrement.difference (value p q l k a b X Y) (value p q l k a b X X))
        (RealLinear.product (evaluate a b disp X Y) (divided p q l k a b X Y)) ∧
      Close j (divided p q l k a b X Y) (divided p q l k a b X X) := by
  obtain ⟨DS,DC⟩ := NamedNextCoefficient0040.completedNext p q l k O H N G
  obtain ⟨r,R,I⟩ := NamedRegularizedDerivative0045.derivative p q l k N O H G
  obtain ⟨s,S,V⟩ := GuardedNextCoefficient0040.supplied p q l k N O H G
  refine ⟨DS,DC,fun j J => ?_⟩
  obtain ⟨t,T,C⟩ := GuardedNextCoefficient0040.continuous p q l k N O H G j J
  let v := max r (max s t)
  have vr : r≤v := Int.le_max_left ..
  have vs : s≤v := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have vt : t≤v := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  refine ⟨v,Int.lt_of_lt_of_le R vr,fun Y HY A => ?_⟩
  obtain ⟨B,D⟩ := V Y HY (clip S vs A)
  exact ⟨B,D,I Y HY (clip R vr A),C Y HY (clip T vt A)⟩

#print axioms firstOrder
end CoefficientPole.NamedDerivativePackage0045
