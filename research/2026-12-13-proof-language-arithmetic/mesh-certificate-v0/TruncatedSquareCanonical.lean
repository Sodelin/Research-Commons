import TruncatedSquare
import CanonicalSecant
set_option autoImplicit false
namespace TruncatedSquareCanonical
open ModulusZone (Value)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic
open TruncatedSquare
variable {a b x y : Value}

private theorem pos_same (h : Same x y) : (0<x.v) ↔ (0<y.v) := by
  have e : x.v*y.d=y.v*x.d := h
  constructor
  · intro hx
    have u := mulPos hx y.pos
    rw [e,timesComm] at u
    exact reflectPos x.pos u
  intro hy
  have u := mulPos hy x.pos
  rw [←e,timesComm] at u
  exact reflectPos y.pos u

theorem bridge (x y : Value) :
    Same (sec x y) (CanonicalSecant.reading val germ x y) := by
  by_cases h : x.v*y.d=y.v*x.d
  · rw [CanonicalSecant.diagonal h]
    unfold sec germ
    by_cases e : 0<x.v
    · have p := (pos_same h).mp e
      rw [dif_pos e,dif_pos p,if_pos e]
      exact GaugeReplay.carryAdd rfl h.symm
    have p := fun v => e ((pos_same h).mpr v)
    rw [dif_neg e,dif_neg p,if_neg e]
    exact rfl
  exact CanonicalSecant.unique_off h (change x y)

theorem modulus_transport (h : CanonicalSecant.HasMod sec a b) :
    CanonicalSecant.HasMod (CanonicalSecant.reading val germ) a b := by
  intro j hj
  obtain ⟨m,f⟩ := h j hj
  refine ⟨m,fun x y u v hx hy hu hv e d => ?_⟩
  have p := f x y u v hx hy hu hv e d
  have g := bridge x y
  have h := bridge u v
  exact ⟨fun s => p.1 (GaugeReplay.carrySep g.symm h.symm s),
    fun s => p.2 (GaugeReplay.carrySep h.symm g.symm s)⟩

def packet (h : CanonicalSecant.HasMod sec a b) : WindowPacket.Packet a b :=
  CanonicalSecant.packet (fun e => respects e) (fun {x y} e => by
    rw [←germ_exact x,←germ_exact y]
    exact diagonal e) (modulus_transport h)

#print axioms bridge
#print axioms modulus_transport
#print axioms packet
end TruncatedSquareCanonical
