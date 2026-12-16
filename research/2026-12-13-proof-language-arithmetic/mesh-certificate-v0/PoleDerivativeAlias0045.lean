import NamedDerivativePackage0045
import NamedIncrementTransport0045
set_option autoImplicit false
namespace CoefficientPole.PoleDerivativeAlias0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open FiniteHornerModulus (eval)
open NamedLeadingBivariate0010 (suffix)
open AdjacentSplice (Same same_trans)
open SymbolicResidual0015 (disp)
open RelationalTail (Family Cauchy)
open NamedGraph (Agree)
open NamedBivariatePolynomial0030 (evaluate)

theorem suffixZero (p : Row) (x y : Value) : Same (suffix p 0 x y) (eval y (coefficients p)) := by
  have A := SymbolicResidual0015.decompose p 0 x y
  have B : Same
      (EndpointMotion.add (SymbolicResidual0015.residual p 0 x y)
        (RealLinear.mul (RationalShiftFactor0000.power (disp x y) 0) (suffix p 0 x y)))
      (suffix p 0 x y) := by
    simp [SymbolicResidual0015.residual,RationalShiftFactor0000.power,eval,Same,
      EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,MovingWindow.atom,Int.mul_left_comm,Int.mul_assoc,Int.mul_comm]
  exact same_trans B.symm (same_trans A.symm (MasonGuardPacket.readPacket p y).symm)

theorem alias (p q : Row) (k : Nat) {a b : Value} {X Y : Family}
    (C : Cauchy (evaluate a b (NamedLeadingBivariate0010.leading p q k) X Y)) :
    Agree (NamedRegularizedDerivative0045.value p q 0 k a b X Y)
      (evaluate a b (NamedLeadingBivariate0010.leading p q k) X Y) :=
  NamedIncrementTransport0045.transport
    ⟨0,fun _ _ x y _ _ _ _ => CubicTiltFTC.prod (suffixZero p x y) rfl⟩ C

#print axioms alias
end CoefficientPole.PoleDerivativeAlias0045
