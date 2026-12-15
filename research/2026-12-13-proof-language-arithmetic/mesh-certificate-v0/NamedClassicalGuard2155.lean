import NamedTightCover2155
import BernsteinDyadicCenter2155
set_option autoImplicit false
namespace CoefficientPole.NamedClassicalGuard2155
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open BernsteinNamedCompact2150 (PointApart)
open NamedTightCover2155 (TightCover BranchCenters)

theorem centers (a b : Value) (O : WindowSlope.le a b) : BranchCenters a b := by
  intro l r H
  exact ⟨BernsteinDyadicCenter2155.name l r,BernsteinDyadicCenter2155.center H O,
    fun _ _ P => BernsteinDyadicCenter2155.late_bounds H O P⟩

theorem tightWithBar (a b : Value) (O : WindowSlope.le a b) (B : GaugeBar.Bar a b) :
    TightCover a b :=
  NamedTightCover2155.fromBar a b (centers a b O) B

theorem classicalTight (a b : Value) (O : WindowSlope.le a b) : TightCover a b :=
  tightWithBar a b O (BisectionBadPath2155.classical_bar a b)

theorem exactWithBar (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (W : 0<BernsteinWindow.gap a b) (B : GaugeBar.Bar a b) (cs : List Value) :
    PointApart p a b ↔ ∃ n, (BernsteinPrunedRawFTC2140.run p a b O n cs).hasGuard=true := by
  rw [BernsteinNamedPruned2145.exact p a b O W cs]
  exact ⟨fun P => NamedTightCover2155.uniform p a b O P (tightWithBar a b O B),
    fun ⟨k,K,H⟩ => BernsteinCompactRunner2150.pointOfUniform p a b k K H⟩

theorem exactClassical (p : Row) (a b : Value) (O : WindowSlope.le a b)
    (W : 0<BernsteinWindow.gap a b) (cs : List Value) :
    PointApart p a b ↔ ∃ n, (BernsteinPrunedRawFTC2140.run p a b O n cs).hasGuard=true :=
  exactWithBar p a b O W (BisectionBadPath2155.classical_bar a b) cs

#print axioms centers
#print axioms exactWithBar
#print axioms exactClassical
end CoefficientPole.NamedClassicalGuard2155
