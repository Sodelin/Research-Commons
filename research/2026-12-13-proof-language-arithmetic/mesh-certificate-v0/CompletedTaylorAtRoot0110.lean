import CompletedTaylorConvergence0110
import RationalGeometricError0110
set_option autoImplicit false
namespace CoefficientPole.CompletedTaylorAtRoot0110
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center)
open RelationalTail (Family)
open MetricChart (Close)
open WindowOscillation (InWindow)
open RationalProgram (Away)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open CofinalError0105 (prefixName)
open GeometricNames0100 (Error)
open HigherQuotientRemainder0050 (slots head evalSlots)
open SquarefreeGuardTransfer (mag)
open SymbolicResidual0015 (disp)
open AdjacentSplice (Same)

theorem atRoot (p q : Row) (l k : Nat) (Q : IntegerPseudoEuclid.Live q.num)
    {a b : Value} (AB : CutAudit.lt a b) {X : Family}
    (D : NamedRootUniquenessInterface2225.RootAt q a b X)
    (K : IntrinsicRootOrder2320.OrderAt q a b X k) :
    ∃ u v, WindowSlope.le a u ∧ CutAudit.lt u v ∧ WindowSlope.le v b ∧ Center u v X ∧
      ∀ Y, Center u v Y → ∀ j : Int, 0<j → ∃ d : Nat, ∀ m, d≤m →
      Close j (prefixName p q l k u v X Y m) (evaluate u v (quotient (suffix p l) (suffix q k)) X Y) :=
  CompletedTaylorConvergence0110.fromRoot p q l k Q AB D K (RationalGeometricError0110.engine p q l k a b)

#print axioms atRoot
end CoefficientPole.CompletedTaylorAtRoot0110
