import LocalWidthIntegral0220
import TernaryRationalLocalWidth0220
set_option autoImplicit false
namespace CoefficientPole.QuotientReverseFTC0220
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open DerivativeSeriesChart0155 (Chart)
open WindowSlope (le)
open CutAudit (lt)
open WindowOscillation (InWindow)
open NamedGraph (Agree constant)
open NamedBivariateGuard0030 (quotient)
open NamedLeadingBivariate0010 (suffix)
open RationalDerivativeFTC0220 (graph)
open RealWindow (Span readings)
open CutHost (Point)
open RationalCancellationTransfer (image)
open PrimitiveIncrement (difference)
open CompletedPacket (increment)

def primitive (p q : Row) (l k : Nat) (x : Value) :=
  quotient (suffix p l) (suffix q k) x

theorem onSubinterval (p q : Row) (l k : Nat) {a b u v : Value} {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (x : Value) (WX : InWindow x a b)
    (L : le a u) (U : le v b) (UV : lt u v) :
    OrdinaryFreeSeam.Integrates (graph p q l k x) u v ∧
      Agree (OrdinaryTag.ordinary (graph p q l k x) u v)
        (constant (increment (primitive p q l k x) u v)) := by
  exact LocalWidthIntegral0220.integral UV (TernaryRationalLocalWidth0220.dense p q l k x u v)
    (TernaryRationalLocalWidth0220.onWindow p q l k C x WX L U)

theorem represented (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) (x : Value) (WX : InWindow x a b)
    (AB : lt a b) {U V : Point} (S : Span a b U V) :
    Agree (readings (graph p q l k x) a b U V)
      (difference (image (primitive p q l k x) a b V) (image (primitive p q l k x) a b U)) :=
  WidthRemainderFTC.local_represented
    (onSubinterval p q l k C x WX (SignedOrderCore.refl _) (SignedOrderCore.refl _) AB).1
    (TernaryRationalLocalWidth0220.localWidth p q l k C x WX) S

#print axioms onSubinterval
#print axioms represented
end CoefficientPole.QuotientReverseFTC0220
