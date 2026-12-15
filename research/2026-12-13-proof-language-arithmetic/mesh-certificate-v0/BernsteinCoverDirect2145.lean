import BernsteinLocalMarginNamed2145
import RawPointFTC2020
set_option autoImplicit false
namespace CoefficientPole.BernsteinCoverDirect2145
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open RationalProgram (Away)
open BernsteinLocalMargin2140 (Cell coverMax NamedAway named_away_iff)
open FiniteMarginCover (Covers Local)
open WindowSlope (le)
open PoleFixture (In)

theorem direct (p : Row) (a b : Value) (O : le a b) (k : Int) (K : 0<k)
    (H : ∀ x, In a b x → Away k (read p x)) (cs : List Value) :
    RawPointFTC.Ordinary p a b cs := by
  apply QuotientPacket.ordinary cs (MasonGuardPacket.coefficients p) O K
  intro x I
  exact SquarefreeGuardTransfer.same_away K (MasonGuardPacket.readPacket p x).symm (H x I)

theorem fixed (p : Row) (a b : Value) (O : le a b)
    (cells : List Cell) (C : Covers cells a b) (k : Int) (K : 0<k)
    (H : ∀ c ∈ cells, ∀ t, In c.1 c.2 t → Away k (read p t)) :
    NamedAway p a b k ∧
    (∀ t, In a b t → Away k (FiniteHornerModulus.eval t (MasonGuardPacket.coefficients p))) ∧
    ∀ cs, RawPointFTC.Ordinary p a b cs := by
  have A : ∀ t, In a b t → Away k (read p t) := by
    intro t T
    obtain ⟨c,I,J⟩ := C t T
    exact H c I t J
  exact ⟨(named_away_iff p a b k).mpr A,
    fun t T => SquarefreeGuardTransfer.same_away K (MasonGuardPacket.readPacket p t).symm (A t T),
    direct p a b O k K A⟩

theorem cover (p : Row) (a b : Value) (O : le a b)
    (cells : List Cell) (C : Covers cells a b) (H : ∀ c ∈ cells, Local (read p) c) :
    ∃ k : Int, 0<k ∧ (∀ c ∈ cells, ∀ t, In c.1 c.2 t → Away k (read p t)) ∧
    NamedAway p a b k ∧
    (∀ t, In a b t → Away k (FiniteHornerModulus.eval t (MasonGuardPacket.coefficients p))) ∧
    ∀ cs, RawPointFTC.Ordinary p a b cs := by
  obtain ⟨k,K,A⟩ := coverMax (read p) cells H
  exact ⟨k,K,A,fixed p a b O cells C k K A⟩

#print axioms direct
#print axioms fixed
#print axioms cover
end CoefficientPole.BernsteinCoverDirect2145
