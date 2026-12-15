import SupportTrackedRoot2220
import CachedStockSweep2220
set_option autoImplicit false
namespace CoefficientPole.ExecutableNamedRefinement2220
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MasonRawMultiplicityBasis (Basis)
open MasonSquarefreeSupport (support)
open MasonGuardRational (read)
open CommonStockBracket2215 (Cell ofEndpoints low high depthFor)
open SupportTrackedRoot2220 (orientedSupport)
open RelationalTail (Family Late Sep)
open MovingWindow (atom)

def atPrecision (f : Value → Int) (c : Cell) (k : Int) : Cell × Nat :=
  CachedStockSweep2220.sweep f c (depthFor k c)

theorem sameNamedRoot {p : Row} (B : Basis p.num) (a b : Value) (O : WindowSlope.le a b)
    (H : ((read (support B) a).v≤0 ∧ 0≤(read (support B) b).v) ∨
      (0≤(read (support B) a).v ∧ (read (support B) b).v≤0)) :
    let c := ofEndpoints a b O
    ∃ r : Bool, ∃ X : Family, NamedContinuity.Center a b X ∧
      NamedGraph.Agree (BernsteinLocalMargin2140.namedImage p a b X) (NamedGraph.constant (atom 0)) ∧
      ∀ k : Int, let w := atPrecision (fun x => (orientedSupport B r x).v) c k
        w.2=depthFor k c ∧ ¬Sep k (low w.1) (high w.1) ∧
        ∀ t, Late X w.2 t → PoleFixture.In (low w.1) (high w.1) t := by
  dsimp only
  obtain ⟨r,X,C,A,T⟩ := SupportTrackedRoot2220.fromBracket B a b O H
  refine ⟨r,X,C,A,?_⟩
  intro k
  dsimp only [atPrecision]
  rw [CachedStockSweep2220.sweep_eq]
  refine ⟨rfl,CommonStockBracket2215.calibrated k _ _,?_⟩
  intro t Z
  exact T _ t Z

#print axioms sameNamedRoot
end CoefficientPole.ExecutableNamedRefinement2220
