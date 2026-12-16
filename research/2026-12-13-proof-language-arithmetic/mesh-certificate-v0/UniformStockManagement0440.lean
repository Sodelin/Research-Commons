import UniformProductRule0440
set_option autoImplicit false
namespace CoefficientPole.UniformStockManagement0440
open ExpUniform0420 (HeightWindow)
open ModulusZone (Value)
open CutHost (Point)
open RealGrid (guess)
open RealTagTree0420 (Graph)
open RelationalTail (Family Late lower_cutoff)
open MovingWindow (atom Near)
open FiniteIntervalBounds (Bounded)
open UniformProductRule0440 (EventualBound OnBound GraphBound UniformContinuous)

theorem boundedMono {M N : Int} {x : Value} (MN : M≤N) (X : Bounded M x) : Bounded N x := by
  have H : WindowSlope.le (atom (-N)) (atom (-M)) := by
    simpa only [WindowSlope.le,atom,Int.mul_one] using Int.neg_le_neg MN
  have K : WindowSlope.le (atom M) (atom N) := by
    simpa only [WindowSlope.le,atom,Int.mul_one] using MN
  exact ⟨Spike.Stack.transV H X.1,Spike.Stack.transV X.2 K⟩

theorem stockMono {M N : Int} {F : Family} (MN : M≤N) (E : EventualBound M F) : EventualBound N F := by
  obtain ⟨n,D⟩ := E
  exact ⟨n,fun x X => boundedMono MN (D x X)⟩

theorem chartMono {F : Point → Point} {l u : Value} {M N : Int}
    (MN : M≤N) (H : OnBound M F l u) : OnBound N F l u :=
  fun T HT => stockMono MN (H T HT)

theorem graphMono {G : Graph} {l u : Value} {M N : Int}
    (MN : M≤N) (H : GraphBound M G l u) : GraphBound N G l u :=
  fun T V HT G => stockMono MN (H T V HT G)

theorem combine {G H : Graph} {P Q : Point → Point} {l u : Value} {M N : Int}
    (MP : 0<M) (F0 : OnBound M P l u) (G0 : GraphBound M G l u)
    (F1 : OnBound N Q l u) (G1 : GraphBound N H l u) :
    ∃ K : Int, 0<K ∧ OnBound K P l u ∧ OnBound K Q l u ∧ GraphBound K G l u ∧ GraphBound K H l u :=
  ⟨max M N,Int.lt_of_lt_of_le MP (Int.le_max_left ..),
    chartMono (Int.le_max_left ..) F0,chartMono (Int.le_max_right ..) F1,
    graphMono (Int.le_max_left ..) G0,graphMono (Int.le_max_right ..) G1⟩

#print axioms combine
end CoefficientPole.UniformStockManagement0440
