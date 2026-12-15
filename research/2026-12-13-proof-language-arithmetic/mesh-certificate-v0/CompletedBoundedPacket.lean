import CompletedPacket
import PacketValueControl
set_option autoImplicit false
namespace CompletedBoundedPacket
open ModulusZone (Value)
open RealGrid (guess)
open WindowOscillation (InWindow)
open WindowPacket (Packet)
open FiniteIntervalBounds (Bounded)
open NamedGraph (Agree)
open RealWindow (Span readings)
open SignedOrderCore PairArithmetic

theorem exact {a b : Value} {X Y : CutHost.Point} (p : Packet a b) {M : Int} (hm : 0<M)
    (h : ∀ x y, InWindow x a b → InWindow y a b → Bounded M (p.sec x y)) (s : Span a b X Y) :
    Agree (readings (WindowPacket.G p) a b X Y)
      (PrimitiveIncrement.difference (NamedQuotient.name a b p.val (guess Y))
        (NamedQuotient.name a b p.val (guess X))) :=
  CompletedPacket.completed p (PacketValueControl.continuity p hm h) s

#print axioms exact
end CompletedBoundedPacket
