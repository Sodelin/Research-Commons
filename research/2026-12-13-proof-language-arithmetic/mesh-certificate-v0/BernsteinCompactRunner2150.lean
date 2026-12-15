import BernsteinNamedCompact2150
import BernsteinCoverCriterion2150
import BernsteinNamedZero2150
set_option autoImplicit false
namespace CoefficientPole.BernsteinCompactRunner2150
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open BernsteinNamedCompact2150 (PointApart Compact)
open BernsteinLocalMargin2140 (NamedAway)

theorem pointOfUniform (p : Row) (a b : Value) (k : Int) (K : 0<k)
    (H : NamedAway p a b k) : PointApart p a b := by
  intro X C
  exact ⟨k,K,H X C⟩

theorem exact (p : Row) (a b : Value) (O : WindowSlope.le a b) (G : 0<BernsteinWindow.gap a b)
    (C : Compact a b) (cs : List Value) :
    PointApart p a b ↔ ∃ n, (BernsteinPrunedRawFTC2140.run p a b O n cs).hasGuard=true := by
  rw [BernsteinNamedPruned2145.exact p a b O G cs]
  exact ⟨fun P => BernsteinNamedCompact2150.uniform p O P C,
    fun ⟨k,K,H⟩ => pointOfUniform p a b k K H⟩

theorem finiteCover (p : Row) (a b : Value) (O : WindowSlope.le a b) (C : Compact a b) :
    PointApart p a b ↔ BernsteinCoverCriterion2150.HasCover p a b := by
  rw [BernsteinCoverCriterion2150.exact p a b O]
  exact ⟨fun P => BernsteinNamedCompact2150.uniform p O P C,
    fun ⟨k,K,H⟩ => pointOfUniform p a b k K H⟩

#print axioms exact
#print axioms finiteCover
end CoefficientPole.BernsteinCompactRunner2150
