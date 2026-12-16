import LogInverseCut0340
import LogLocatedHeight0335
set_option autoImplicit false
namespace CoefficientPole.LogInverseLocated0340
open ModulusZone (Value)
open WindowOscillation (InWindow)
open LogInverseCut0340 (a b below above L U InteriorLocated InteriorRound)

theorem interior : InteriorLocated :=
  fun _ _ X _ XY => LogLocatedHeight0335.locate (LogInverseCut0340.inputAboveOne X) XY

theorem interiorL {x : Value} (X : InWindow x a b) : L x ↔ below x := by
  exact ⟨fun E => E.elim (fun F => (Int.not_le_of_gt F X.1).elim) And.right,
    fun E => .inr ⟨X,E⟩⟩

theorem interiorU {x : Value} (X : InWindow x a b) : U x ↔ above x := by
  exact ⟨fun E => E.elim (fun F => (Int.not_le_of_gt F X.2).elim) And.right,
    fun E => .inr ⟨X,E⟩⟩

theorem pointBelow (R : InteriorRound) {x : Value} (X : InWindow x a b) :
    CutHost.less (CutHost.rat x) (LogInverseCut0340.inverse interior R) ↔ below x :=
  CutHost.left.trans (interiorL X)

theorem pointAbove (R : InteriorRound) {x : Value} (X : InWindow x a b) :
    CutHost.less (LogInverseCut0340.inverse interior R) (CutHost.rat x) ↔ above x :=
  CutHost.right.trans (interiorU X)

#print axioms interior
#print axioms interiorL
#print axioms interiorU
#print axioms pointBelow
#print axioms pointAbove
end CoefficientPole.LogInverseLocated0340
