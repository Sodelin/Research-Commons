import MasonGuardPacket1915
set_option autoImplicit false
namespace CoefficientPole.MasonGuardBox
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients readPacket)
open MasonSquarefreeSupport (support upper)
open MasonRawMultiplicityBasis (Basis)
open MovingWindow (atom)
open WindowSlope (le)
open RationalProgram (Away)
open WindowOscillation (InWindow)
open FiniteHornerModulus (enclosure enclosure_pos encloses)

theorem quotientBox (q : Row) (a b : Value) :
    ∃ L : Int, 0<L ∧ ∀ x, InWindow x a b → PoleFixture.Box L (read q x) := by
  obtain ⟨M,hm,K⟩ := CubicTiltFTC.major a b
  refine ⟨enclosure M (coefficients q),enclosure_pos hm _,fun x X=>?_⟩
  have E := readPacket q x
  have F := encloses hm (K x X) (coefficients q)
  exact ⟨GaugeReplay.carryLe rfl E F.1,GaugeReplay.carryLe E rfl F.2⟩

theorem checkedFromSupport {p : Row} (B : Basis p.num) (d : Nat) (D : B.rows.length ≤ d)
    {a b : Value} (ab : le a b) {n : Int} (hn : 0<n)
    (S : ∀ x, InWindow x a b → Away n (read (support B) x)) :
    ∃ (k : Int) (s : RationalProgram.Tree),
      RationalProgram.verify a b s (.recip k (QuotientPacket.expression (coefficients p))) = true := by
  obtain ⟨L,hL,H⟩ := quotientBox (upper B d D).quotient a b
  exact MasonGuardPacket.checked B d D ab hn hL S H

#print axioms quotientBox
#print axioms checkedFromSupport
end CoefficientPole.MasonGuardBox
