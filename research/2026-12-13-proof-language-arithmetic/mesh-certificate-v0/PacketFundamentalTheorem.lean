import PacketBothFTC
import PacketFiniteBound
set_option autoImplicit false
namespace PacketFundamentalTheorem
open ModulusZone (Value)
open CutAudit (lt)
open RelationalTail (Lower Upper)
open RealWindow (Span readings)
open SignedOrderCore (weak)
open PacketBothFTC (change)
variable {a b : Value}

/-- Both calculus directions on a strictly ordered rational ambient window,
    with arbitrary strictly ordered represented real subintervals. The only
    analytic data are the secant packet and its own compatibility/modulus. -/
theorem both (p : WindowPacket.Packet a b) (ab : lt a b) :
    RationalProgram.Result (WindowPacket.G p) a b ∧ ∀ X Y, Span a b X Y → ∀ q : Value,
      (Lower (readings (WindowPacket.G p) a b X Y) q ↔ Lower (change a b p.val X Y) q) ∧
      (Upper (readings (WindowPacket.G p) a b X Y) q ↔ Upper (change a b p.val X Y) q) := by
  obtain ⟨M,hm,h⟩ := PacketFiniteBound.diagonal p (weak ab)
  exact PacketBothFTC.both p ab hm h

#print axioms both
end PacketFundamentalTheorem
