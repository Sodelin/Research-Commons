import TruncatedGerm
import TruncatedValueControl
import TruncatedSquareCanonical
set_option autoImplicit false
namespace TruncatedSquareFTC
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
open MovingWindow (Near atom)
open AdjacentSplice (Same)
open TruncatedSquare
variable {a b : Value}

theorem modulus (a b : Value) : CanonicalSecant.HasMod (CanonicalSecant.reading val germ) a b := by
  apply CanonicalSecantAway.modulus (TruncatedValueControl.control (TruncatedGerm.value_mod a b))
  · intro j hj
    exact ⟨2*j,mulPos (positive 1) hj,fun x y _ _ h => TruncatedGerm.germ_mod hj h⟩
  intro j hj
  refine ⟨2*j,mulPos (positive 1) hj,fun x y _ _ h => ?_⟩
  have p := TruncatedGerm.near_diagonal hj h
  have e := TruncatedSquareCanonical.bridge x y
  exact ⟨fun q => p.1 (GaugeReplay.carrySep e.symm rfl q),
    fun q => p.2 (GaugeReplay.carrySep rfl e.symm q)⟩

def packet (a b : Value) : WindowPacket.Packet a b :=
  CanonicalSecant.packet (fun e => respects e) (fun {x y} e => by
    rw [←germ_exact x,←germ_exact y]
    exact diagonal e) (modulus a b)

theorem graph (x w : Value) : WindowPacket.G (packet a b) x w ↔ Same (germ x) w := by
  change Same (CanonicalSecant.reading val germ x x) w ↔ Same (germ x) w
  rw [CanonicalSecant.diagonal (show Same x x from rfl)]

theorem both (ab : lt a b) :
    RationalProgram.Result (WindowPacket.G (packet a b)) a b ∧
    ∀ X Y, RealWindow.Span a b X Y → ∀ q : Value,
      (RelationalTail.Lower (RealWindow.readings (WindowPacket.G (packet a b)) a b X Y) q ↔
        RelationalTail.Lower (PacketBothFTC.change a b val X Y) q) ∧
      (RelationalTail.Upper (RealWindow.readings (WindowPacket.G (packet a b)) a b X Y) q ↔
        RelationalTail.Upper (PacketBothFTC.change a b val X Y) q) :=
  PacketFundamentalTheorem.both (packet a b) ab

theorem crossing_fixture : Same (CanonicalSecant.reading val germ (atom (-1)) (atom 1))
    ⟨1,2,positive 1⟩ := by unfold Same; decide

theorem crossing_increment :
    Same (CanonicalSecant.change val (atom (-1)) (atom 1)) (atom 1) := by unfold Same; decide

#print axioms modulus
#print axioms packet
#print axioms graph
#print axioms both
#print axioms crossing_fixture
#print axioms crossing_increment
end TruncatedSquareFTC
