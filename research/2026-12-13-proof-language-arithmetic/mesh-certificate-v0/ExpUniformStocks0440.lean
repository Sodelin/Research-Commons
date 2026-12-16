import UniformProductRule0440
import ReflectedExpIntegral0435
set_option autoImplicit false

namespace CoefficientPole.ExpUniformStocks0440
open ModulusZone (Value)
open CutHost (Point less)
open MetricChart (Close)
open RealGrid (guess)
open OrientedCut (neg)
open ExpUniform0420 (HeightWindow)
open ExpReflectedDerivative0435 (reflect reflectedExp reflectClose window)
open CompletedExpCut0400 (exp)
open UniformProductRule0440 (EventualBound OnBound GraphBound UniformContinuous)
open FiniteIntervalBounds (Bounded)

theorem metricExp (l u : Value) : UniformContinuous exp l u := by
  intro j J
  obtain ⟨b,B,F⟩ := ExpUniform0420.uniform l u
  have K (i : Int) (I : 0<i) : 0<2*i := Int.mul_pos (by decide) I
  exact ⟨_,K _ (K _ (K _ (Int.mul_pos (K _ (K _ J)) B))),
    fun A C HA HC N => F j J A C HA HC N⟩

theorem metricReflected (l u : Value) : UniformContinuous reflectedExp l u := by
  intro j J
  obtain ⟨m,M,F⟩ := metricExp (neg u) (neg l) j J
  have M2 : 0<2*m := Int.mul_pos (by decide) M
  exact ⟨_,Int.mul_pos (by decide) M2,fun A B HA HB C =>
    F (reflect A) (reflect B) (window HA) (window HB) (reflectClose M C)⟩

private theorem insideStock (l u : Value) :
    ∃ M : Int, 0<M ∧ ∀ T, HeightWindow l u T → EventualBound M (guess T) := by
  obtain ⟨M,MP,W⟩ := WeightedReal0420.namedBox l u
  exact ⟨M,MP,fun T H => by
    obtain ⟨n,N,_⟩ := W T T (RealExpConvergence0425.inside H) (RealExpConvergence0425.inside H)
    exact ⟨n,N⟩⟩

private theorem fromCuts {l u : Value} {T : Point} (L : T.L l) (U : T.U u) : HeightWindow l u T :=
  ⟨fun H => CutHost.asymm H (CutHost.left.mpr L),
    fun H => CutHost.asymm H (CutHost.right.mpr U)⟩

theorem exponential (l u : Value) : ∃ M : Int, 0<M ∧ OnBound M exp l u := by
  obtain ⟨a,b,_,_,_,W⟩ := ExpUniform0420.practicalChart l u
  obtain ⟨M,MP,F⟩ := insideStock a b
  exact ⟨M,MP,fun T H => F (exp T) (fromCuts (W T H).1 (W T H).2.1)⟩

private theorem monotone {M N : Int} {x : Value} (MN : M≤N) (X : Bounded M x) :
    Bounded N x := by
  have H : (MovingWindow.atom (-N)).v*(MovingWindow.atom (-M)).d ≤
      (MovingWindow.atom (-M)).v*(MovingWindow.atom (-N)).d := by
    simp only [MovingWindow.atom,Int.mul_one]
    exact Int.neg_le_neg MN
  have K : WindowSlope.le (MovingWindow.atom M) (MovingWindow.atom N) := by
    simpa only [WindowSlope.le,MovingWindow.atom,Int.mul_one] using MN
  exact ⟨Spike.Stack.transV H X.1,Spike.Stack.transV X.2 K⟩

private theorem enlarge {M N : Int} {F : RelationalTail.Family} (MN : M≤N) (E : EventualBound M F) :
    EventualBound N F := by
  obtain ⟨n,N⟩ := E
  exact ⟨n,fun x X => monotone MN (N x X)⟩

theorem reflectedBoth (l u : Value) :
    ∃ M : Int, 0<M ∧ OnBound M reflectedExp l u ∧
      GraphBound M ExpReflectedDerivative0435.derivativeGraph l u := by
  obtain ⟨a,b,_,_,_,W⟩ := ExpUniform0420.practicalChart (neg u) (neg l)
  obtain ⟨M,MP,F⟩ := insideStock a b
  obtain ⟨N,NP,G⟩ := insideStock (neg b) (neg a)
  have S (T : Point) (H : HeightWindow l u T) : HeightWindow a b (reflectedExp T) :=
    fromCuts (W (reflect T) (window H)).1 (W (reflect T) (window H)).2.1
  refine ⟨max M N,Int.lt_of_lt_of_le MP (Int.le_max_left ..),fun T H => ?_,fun T V H E => ?_⟩
  · exact enlarge (Int.le_max_left ..) (F _ (S T H))
  · change V = reflect (reflectedExp T) at E
    subst V
    exact enlarge (Int.le_max_right ..) (G _ (window (S T H)))

#print axioms metricExp
#print axioms metricReflected
#print axioms exponential
#print axioms reflectedBoth
end CoefficientPole.ExpUniformStocks0440
