import SeamSecant
import PiecewiseValueMod0710
set_option autoImplicit false
namespace FiniteSecantChain
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open AdjacentSplice (Same)
open PiecewiseValueMod0710 (LocalChain)

inductive Chain (F D : Value → Value) : Value → Value → Prop
  | single {a b : Value} : le a b →
    CompletedPacket.ValueMod F a b → CompletedPacket.ValueMod D a b →
    SeamSecant.Local F D a b → Chain F D a b
  | append {a m b : Value} : Chain F D a m → le m b →
    CompletedPacket.ValueMod F m b → CompletedPacket.ValueMod D m b →
    SeamSecant.Local F D m b → Chain F D a b

theorem admit {F D : Value → Value} {a b : Value}
    (fr : ∀ {x y}, Same x y → Same (F x) (F y))
    (dr : ∀ {x y}, Same x y → Same (D x) (D y))
    (h : Chain F D a b) :
    le a b ∧ CompletedPacket.ValueMod F a b ∧ CompletedPacket.ValueMod D a b ∧
      SeamSecant.Local F D a b := by
  induction h with
  | single ab f d l => exact ⟨ab,f,d,l⟩
  | append _ mb f d l h =>
    obtain ⟨am,Fm,Dm,Lm⟩ := h
    have order := (PiecewiseValueMod0710.finite_glue
      (LocalChain.append (LocalChain.single am Fm) mb f)).1
    have F' := PiecewiseValueMod0710.glue am mb Fm f
    have D' := PiecewiseValueMod0710.glue am mb Dm d
    exact ⟨order,F',D',SeamSecant.local_glue fr dr Lm l D'⟩

def packet {F D : Value → Value} {a b : Value}
    (fr : ∀ {x y}, Same x y → Same (F x) (F y))
    (dr : ∀ {x y}, Same x y → Same (D x) (D y))
    (h : Chain F D a b) : WindowPacket.Packet a b :=
  let p := admit fr dr h
  LocalSecantAdmission.admission p.1 fr dr p.2.1 p.2.2.1 p.2.2.2

theorem both {F D : Value → Value} {a b : Value} (ab : lt a b)
    (fr : ∀ {x y}, Same x y → Same (F x) (F y))
    (dr : ∀ {x y}, Same x y → Same (D x) (D y))
    (h : Chain F D a b) :
    RationalProgram.Result (WindowPacket.G (packet fr dr h)) a b ∧
    ∀ X Y, RealWindow.Span a b X Y → ∀ q : Value,
      (RelationalTail.Lower (RealWindow.readings (WindowPacket.G (packet fr dr h)) a b X Y) q ↔
        RelationalTail.Lower (PacketBothFTC.change a b F X Y) q) ∧
      (RelationalTail.Upper (RealWindow.readings (WindowPacket.G (packet fr dr h)) a b X Y) q ↔
        RelationalTail.Upper (PacketBothFTC.change a b F X Y) q) :=
  PacketFundamentalTheorem.both (packet fr dr h) ab

#print axioms admit
#print axioms packet
#print axioms both
end FiniteSecantChain
