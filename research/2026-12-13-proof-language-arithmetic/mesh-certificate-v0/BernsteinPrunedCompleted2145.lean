import BernsteinNamedPruned2145
import BernsteinNamedFTC2145
import QuotientRealEndpoint
set_option autoImplicit false
namespace CoefficientPole.BernsteinPrunedCompleted2145
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardPacket (coefficients)
open RelationalTail (Lower Upper)
open QuotientPacket (slope)

theorem cuts (p : Row) (a b : Value) (AB : CutAudit.lt a b)
    (O : WindowSlope.le a b) (G : 0<BernsteinWindow.gap a b) (n : Nat) (cs : List Value)
    (H : (BernsteinPrunedRawFTC2140.run p a b O n cs).hasGuard=true)
    {X Y : CutHost.Point} (S : RealWindow.Span a b X Y) (q : Value) :
    (Lower (RealWindow.readings (slope cs (coefficients p)) a b X Y) q ↔
        Lower (QuotientRealEndpoint.change a b cs (coefficients p) X Y) q) ∧
    (Upper (RealWindow.readings (slope cs (coefficients p)) a b X Y) q ↔
        Upper (QuotientRealEndpoint.change a b cs (coefficients p) X Y) q) := by
  obtain ⟨k,K,W⟩ := (BernsteinNamedPruned2145.exact p a b O G cs).mp ⟨n,H⟩
  exact QuotientRealEndpoint.endpoint cs (coefficients p) AB K (BernsteinNamedFTC2145.transfer K W) S q

#print axioms cuts
end CoefficientPole.BernsteinPrunedCompleted2145
