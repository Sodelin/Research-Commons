import RationalDerivativeFTC0220
set_option autoImplicit false
namespace CoefficientPole.UniformRationalMesh0225
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open WindowOscillation (InWindow)
open WindowSlope (le)
open MovingWindow (Near)
open RationalDerivativeFTC0220 (packet graph graphEq)
open DerivativeSeriesChart0155 (Chart)
open NamedLeadingBivariate0010 (suffix)
open NamedBivariateGuard0030 (quotient)
open EndpointMotion (add)
open OrientedCut (neg)
open FreeSeam (Block)

abbrev increment (p q : Row) (l k : Nat) (x u v : Value) :=
  add (quotient (suffix p l) (suffix q k) x v)
    (neg (quotient (suffix p l) (suffix q k) x u))

/-- The cutoff is chosen before the rational center, not by applying
    a theorem which chooses a separate mesh for every center. Width,
    not the number of leaves, pays for the error. -/
theorem uniform (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) {t : Int} (T : 0<t) :
    ∃ e : Int, 0<e ∧ ∀ i, e≤i → ∀ x, InWindow x a b →
      ∀ u v w, le a u → le v b → Block (graph p q l k x) a b i u v w →
        Near t w (increment p q l k x u v) := by
  obtain ⟨M,MP,B⟩ := CubicTiltFTC.major a b
  let j := t*(M+M)+1
  have J : 0<j := Int.add_pos_of_nonneg_of_pos
    (Int.mul_nonneg (Int.le_of_lt T) (Int.add_nonneg (Int.le_of_lt MP) (Int.le_of_lt MP))) (by decide)
  obtain ⟨e,E,K⟩ := (TernarySecantGuard0215.secantControl p q l k H).near j J
  refine ⟨e,E,fun i I x WX u v w AU VB W => ?_⟩
  have C : WindowPacket.Mod (packet p q l k H x WX).sec a b j e :=
    fun y z y' z' WY WZ WY' WZ' CY CZ =>
      K x y z x y' z' WX WY WZ WX WY' WZ' (CanonicalSecant.same_near E rfl) CY CZ
  rw [←graphEq p q l k H x WX] at W
  obtain ⟨g,R⟩ := W
  have UV := StepMesh.ordered g
  have F := PacketMeshExact.allowance (packet p q l k H x WX) E J C I R AU VB
  have L := PacketMeshExact.width_budget T
    (B u ⟨AU,Spike.Stack.transV UV VB⟩) (B v ⟨Spike.Stack.transV AU UV,VB⟩)
  exact ⟨GaugeLedger.small T J L F.2,GaugeLedger.small T J L F.1⟩

#print axioms uniform
end CoefficientPole.UniformRationalMesh0225
