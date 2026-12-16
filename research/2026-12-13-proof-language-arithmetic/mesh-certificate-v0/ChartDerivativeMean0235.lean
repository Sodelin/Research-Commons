import RationalMeshMean0235
import RationalDerivativeFTC0220
import TernarySecantGuard0215
set_option autoImplicit false
namespace CoefficientPole.ChartDerivativeMean0235
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Sep)
open DerivativeSeriesChart0155 (Chart)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open WindowSlope (le)
open OrdinaryTag (Sum)
open RationalDerivativeFTC0220 (graph)
open CompletedActualDerivative0200 (actual)
open OffCenterQuotientSecant0200 (read diagonal)

private theorem bothInCell {m : Int} (M : 0<m) {y z p q : Value}
    (YP : le y p) (PZ : le p z) (YQ : le y q) (QZ : le q z) (F : ¬Sep m y z) :
    Near m p q :=
  ⟨fun A => F (CutMesh.left M YP (CutMesh.right M QZ A)),
    fun A => F (CutMesh.left M YQ (CutMesh.right M PZ A))⟩

/-- Shrinking the outer interval, not the internal partition count,
    controls the mean of every derivative-tagged mesh at once. -/
theorem nearTag (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (C : Chart p q l k a b X s P N) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ x u v t w, InWindow x a b → InWindow u a b → InWindow v a b →
      le u t → le t v → ¬Sep m u v →
      ∀ i, Sum (graph p q l k x) i u v w →
        Near j (RationalMeshMean0235.mean u v w) (actual p q l k x t) := by
  obtain ⟨m,M,Mod⟩ := (TernarySecantGuard0215.secantControl p q l k C).near j J
  refine ⟨m,M,fun x u v t w WX WU WV UT TV F i S => ?_⟩
  have WT : InWindow t a b := ⟨Spike.Stack.transV WU.1 UT,Spike.Stack.transV TV WV.2⟩
  apply RationalMeshMean0235.nearTag S J
  intro y z UY YV G
  have WY : InWindow y a b := ⟨Spike.Stack.transV WU.1 UY,Spike.Stack.transV YV WV.2⟩
  have K := bothInCell M UY YV UT TV F
  have E := Mod x y y x t t WX WY WY WX WT WT (CanonicalSecant.same_near M rfl) K K
  have Z := AdjacentSplice.same_trans (diagonal p q l k x y) G
  have D := diagonal p q l k x t
  exact ⟨fun B => E.1 (GaugeReplay.carrySep Z.symm D.symm B),
    fun B => E.2 (GaugeReplay.carrySep D.symm Z.symm B)⟩

#print axioms nearTag
end CoefficientPole.ChartDerivativeMean0235
