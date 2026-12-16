import NamedDerivativePackage0045
import CompletedLiteralSecant0045
set_option autoImplicit false
namespace CoefficientPole.PoleDerivativeAtRoot0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (Agree)
open MetricChart (Close)
open NamedRegularizedDerivative0045 (value divided)
open SymbolicResidual0015 (disp)
open NamedBivariatePolynomial0030 (evaluate)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)

theorem firstOrderAtRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : RootAt q a b X) (K : OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧
      Supply (divided p q l k u v X X) ∧ Cauchy (divided p q l k u v X X) ∧
      ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ Y, Center u v Y → Close m X Y →
        Supply (divided p q l k u v X Y) ∧ Cauchy (divided p q l k u v X Y) ∧
        Agree (PrimitiveIncrement.difference (value p q l k u v X Y) (value p q l k u v X X))
          (RealLinear.product (evaluate u v disp X Y) (divided p q l k u v X Y)) ∧
        Close j (divided p q l k u v X Y) (divided p q l k u v X X) ∧
        (IsolatedPoleGuard0035.Apart X Y →
          Close j (evaluate u v (ExactDividedRead0045.divided p q l k) X Y)
            (divided p q l k u v X X)) := by
  have O := SignedOrderCore.weak AB
  obtain ⟨u,v,z,A,B,C,T,W,Z,G,_,_⟩ := SymbolicLeadingReceipt0000.model p q q k Q O D K
  obtain ⟨S,H,L⟩ := NamedDerivativePackage0045.firstOrder p q l k Z B W G
  refine ⟨u,v,A,T AB,C,S,H,fun j J => ?_⟩
  obtain ⟨m,M,P⟩ := L j J
  obtain ⟨n,N,F⟩ := CompletedLiteralSecant0045.limit p q l k Z B W G j J
  refine ⟨max m n,Int.lt_of_lt_of_le M (Int.le_max_left ..),fun Y CY R => ?_⟩
  obtain ⟨YS,YC,YF,YL⟩ := P Y CY (NamedContinuity.clip M (Int.le_max_left ..) R)
  exact ⟨YS,YC,YF,YL,fun YSep => (F Y CY (NamedContinuity.clip N (Int.le_max_right ..) R) YSep).2.2⟩

theorem zeroNumerator (p : Row) (x y : Value) :
    AdjacentSplice.Same (NamedLeadingBivariate0010.suffix p 0 x y)
      (FiniteHornerModulus.eval y (MasonGuardPacket.coefficients p)) := by
  have D := SymbolicResidual0015.decompose p 0 x y
  have H : AdjacentSplice.Same
      (EndpointMotion.add (SymbolicResidual0015.residual p 0 x y)
        (RealLinear.mul (RationalShiftFactor0000.power (disp x y) 0)
          (NamedLeadingBivariate0010.suffix p 0 x y)))
      (NamedLeadingBivariate0010.suffix p 0 x y) := by
    simp [SymbolicResidual0015.residual,RationalShiftFactor0000.power,FiniteHornerModulus.eval,
      MovingWindow.atom,AdjacentSplice.Same,EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,
      Int.mul_left_comm,Int.mul_comm,Int.mul_assoc]
  exact AdjacentSplice.same_trans H.symm
    (AdjacentSplice.same_trans D.symm (MasonGuardPacket.readPacket p y).symm)

#print axioms zeroNumerator
#print axioms firstOrderAtRoot
end CoefficientPole.PoleDerivativeAtRoot0045
