import IntegratingFactorCancellation0435
import UniformProductRule0440
set_option autoImplicit false
namespace CoefficientPole.ODEUniformUniqueness0440
open CutHost (Point rat less)
open ModulusZone (Value)
open MovingWindow (atom)
open RelationalTail (Family Late)
open NamedGraph (Agree)
open RateGate (Ready)
open MetricChart (Close)
open RealGrid (guess)
open RealLinear (product)
open PiecewiseMesh (pair)
open ProductPoint0405 (point)
open ExpUniform0420 (HeightWindow)
open ExpReflectedDerivative0435 (reflect reflectedExp)
open GenericUniformFTC0430 (UniformDerivative)
open ZeroDerivativeUniform0430 (zeroGraph)
open UniformProductRule0440 (OnBound UniformContinuous)
open OrientedCut (neg)
open CompletedDeductiveExp0400 (exp)

def selfGraph (F : Point → Point) : RealTagTree0420.Graph := fun T V => V = F T

theorem reflectedBounds (l u : Value) :
    ∃ M N : Int, 0<M ∧ 0<N ∧ OnBound M reflectedExp l u ∧
      OnBound N (fun T => reflect (reflectedExp T)) l u := by
  obtain ⟨a,b,_,_,_,H⟩ := ExpUniform0420.practicalChart (neg u) (neg l)
  obtain ⟨M,MP,A⟩ := WeightedReal0420.namedBox a b
  obtain ⟨N,NP,B⟩ := WeightedReal0420.namedBox (neg b) (neg a)
  refine ⟨M,N,MP,NP,?_,?_⟩
  · intro T WT
    have I := (H (reflect T) (ExpReflectedDerivative0435.window WT)).2.2
    obtain ⟨n,Z,_⟩ := A (reflectedExp T) (reflectedExp T) I I
    exact ⟨n,Z⟩
  · intro T WT
    obtain ⟨AL,BU,_⟩ := H (reflect T) (ExpReflectedDerivative0435.window WT)
    have C : HeightWindow a b (reflectedExp T) := ⟨CutHost.asymm (CutHost.left.mpr AL),
      CutHost.asymm (CutHost.right.mpr BU)⟩
    have I := RealExpConvergence0425.inside (ExpReflectedDerivative0435.window C)
    obtain ⟨n,Z,_⟩ := B (reflect (reflectedExp T)) (reflect (reflectedExp T)) I I
    exact ⟨n,Z⟩

theorem reflectedUniform (l u : Value) : UniformContinuous reflectedExp l u := by
  obtain ⟨b,B,F⟩ := ExpUniform0420.uniform (neg u) (neg l)
  intro j J
  let k := 2*(2*(2*((2*(2*j))*b.v)))
  have D {i : Int} (I : 0<i) : 0<2*i := Int.mul_pos (by decide) I
  have K : 0<k := D (D (D (Int.mul_pos (D (D J)) B)))
  exact ⟨2*(2*k),D (D K),fun A B WA WB C =>
    F j J (reflect A) (reflect B) (ExpReflectedDerivative0435.window WA)
      (ExpReflectedDerivative0435.window WB) (ExpReflectedDerivative0435.reflectClose K C)⟩

theorem productComm (A B : Point) : Agree (product (guess A) (guess B)) (product (guess B) (guess A)) := by
  apply CofinalSameAgreement0215.agree (ProductPoint0405.ready A B).2 (ProductPoint0405.ready B A).2
  intro n
  obtain ⟨x,X⟩ := RealGrid.supply A n
  obtain ⟨y,Y⟩ := RealGrid.supply B n
  exact ⟨_,_,ProductPoint0405.fromCoordinates X Y,ProductPoint0405.fromCoordinates Y X,
    by simp only [AdjacentSplice.Same,RealLinear.mul,Int.mul_comm x.v y.v,Int.mul_comm x.d y.d]⟩

theorem pointComm (A B : Point) : point A B = point B A := by
  apply IntegratingFactor0435.eqOfAgree
  have AB := ProductPoint0405.nameAgree A B
  have BA := ProductPoint0405.nameAgree B A
  exact NamedGraph.trans (ProductPoint0405.ready A B).1 ⟨AB.2,AB.1⟩
    (NamedGraph.trans (ProductPoint0405.ready B A).1 (productComm A B) BA)

theorem sumProductZero (E F : Point) :
    ExponentialProduct0405.addPoint (point F E) (point F (reflect E)) = rat (atom 0) := by
  let A := point F E
  let B := point F (reflect E)
  let S := ExponentialProduct0405.addPoint A B
  have N := CompletedExpContinuity0415.nameGuess S
  have I := ExponentialProduct0405.sumRead A B
  have P := ProductPoint0405.nameAgree F E
  have Q := ProductPoint0405.nameAgree F (reflect E)
  have RP := ProductPoint0405.ready F E
  have RQ := ProductPoint0405.ready F (reflect E)
  have SP := PiecewiseMesh.supply.mpr ⟨RP.1,RQ.1⟩
  have Z := IntegratingFactorCancellation0435.completed E F
  have RN := PiecewiseMesh.supply.mpr ⟨(ProductPoint0405.ready E F).1,
    (ProductPoint0405.ready (reflect E) F).1⟩
  have AP := NamedGraph.trans (RealGrid.supply A) P
    ⟨(CompletedExpContinuity0415.nameGuess A).2,(CompletedExpContinuity0415.nameGuess A).1⟩
  have BQ := NamedGraph.trans (RealGrid.supply B) Q
    ⟨(CompletedExpContinuity0415.nameGuess B).2,(CompletedExpContinuity0415.nameGuess B).1⟩
  have K := DirectedWindowCalculus.pair_agree AP BQ
  apply IntegratingFactor0435.eqOfAgree
  exact NamedGraph.trans (CutHost.name_exact S).1 ⟨N.2,N.1⟩
    (NamedGraph.trans (ExponentialProduct0405.sumReady A B).1 ⟨I.2,I.1⟩
      (NamedGraph.trans SP ⟨K.2,K.1⟩
        (NamedGraph.trans RN (DirectedWindowCalculus.pair_agree (productComm F E)
          (productComm F (reflect E))) Z)))

theorem boundMono {M N : Int} (MN : M≤N) {F : Point → Point} {l u : Value}
    (H : OnBound M F l u) : OnBound N F l u := by
  intro T W
  obtain ⟨n,N0⟩ := H T W
  have L : WindowSlope.le (atom (-N)) (atom (-M)) := by
    simpa only [WindowSlope.le,atom,Int.mul_one] using (Int.neg_le_neg MN)
  have U : WindowSlope.le (atom M) (atom N) := by
    simpa only [WindowSlope.le,atom,Int.mul_one] using MN
  exact ⟨n,fun x X => ⟨Spike.Stack.transV L (N0 x X).1,Spike.Stack.transV (N0 x X).2 U⟩⟩

theorem productZero {F : Point → Point} {l u : Value} {M : Int} (MP : 0<M)
    (H : OnBound M F l u) (FC : UniformContinuous F l u)
    (D : UniformDerivative (selfGraph F) F l u) :
    UniformDerivative zeroGraph (fun T => point (reflectedExp T) (F T)) l u := by
  obtain ⟨N,K,NP,KP,E0,E1⟩ := reflectedBounds l u
  let B := max M (max N K)
  have MB : M≤B := Int.le_max_left .. 
  have NB : N≤B := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have KB : K≤B := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  have BP := Int.lt_of_lt_of_le MP MB
  have F0 := boundMono MB H
  have E0' := boundMono NB E0
  have E1' := boundMono KB E1
  have G0 : UniformProductRule0440.GraphBound B (selfGraph F) l u := by
    intro T V W Z
    change V=F T at Z
    subst V
    exact F0 T W
  have G1 : UniformProductRule0440.GraphBound B ExpReflectedDerivative0435.derivativeGraph l u := by
    intro T V W Z
    change V=reflect (reflectedExp T) at Z
    subst V
    exact E1' T W
  have U := UniformProductRule0440.uniform BP F0 E0' G0 G1 FC (reflectedUniform l u) D
    (ExpReflectedDerivative0435.uniform l u)
  intro e E
  obtain ⟨m,MM,V⟩ := U e E
  refine ⟨m,MM,fun T A C Z HT HA HC AC Z0 XA XC => ?_⟩
  change Z=rat (atom 0) at Z0
  have G : UniformProductRule0440.graph (selfGraph F) ExpReflectedDerivative0435.derivativeGraph
      F reflectedExp T Z :=
    ⟨F T,reflect (reflectedExp T),rfl,rfl,Z0.trans (sumProductZero (reflectedExp T) (F T)).symm⟩
  have G0 := V T A C Z HT HA HC AC G XA XC
  have C0 : UniformProductRule0440.primitive F reflectedExp = fun T => point (reflectedExp T) (F T) :=
    funext (fun T => pointComm (F T) (reflectedExp T))
  rw [C0] at G0
  exact G0

/-- Uniform bounded-window IVP uniqueness, keeping the two independently
    moving secant endpoints, and allowing arbitrary completed evaluation
    points, including the closed chart boundaries. -/
theorem normalized {F : Point → Point} {l u : Value} {M : Int} {T : Point}
    (MP : 0<M) (H : OnBound M F l u) (FC : UniformContinuous F l u)
    (D : UniformDerivative (selfGraph F) F l u)
    (H0 : HeightWindow l u (rat (atom 0))) (HT : HeightWindow l u T)
    (I : CutHost.Same (F (rat (atom 0))) (rat (atom 1))) : F T = exp T :=
  NormalizedExponentialIVP0435.uniqueFromNormalized (productZero MP H FC D) H0 HT I

#print axioms reflectedBounds
#print axioms reflectedUniform
#print axioms sumProductZero
#print axioms productZero
#print axioms normalized
end CoefficientPole.ODEUniformUniqueness0440
