import ScalarExpODE0445
set_option autoImplicit false
namespace CoefficientPole.ScalarExpAll0445
open ModulusZone (Value)
open CutHost (Point less rat)
open RelationalTail (Family Late Lower Upper Sep lower_cutoff)
open NamedGraph (Agree constant)
open MetricChart (Close)
open AnchoredMean (Up)
open RealGrid (guess)
open MovingWindow (atom Near)
open ProductPoint0405 (point samples)
open PrimitiveIncrement (difference)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same)
open WindowSlope (area)
open CompletedExpCut0400 (exp)
open GenericUniformFTC0430 (UniformDerivative secant)
open ExpUniform0420 (HeightWindow)
open CalibrationCharacterization (Ready)
local notation "mul" => RealLinear.mul
local notation "prod" => RealLinear.product


open ScalarExpODE0445 (phase solution law SeparatedZero phaseUp phaseChart phaseContinuous scaleRecode)
open UniformProductRule0440 (EventualBound UniformContinuous)
open FiniteIntervalBounds (Bounded)

private theorem phaseApart {K A B : Point} (K0 : SeparatedZero K) (AB : less A B) :
    less (phase K A) (phase K B) ∨ less (phase K B) (phase K A) := by
  apply CompletedPointApart0415.order
  rcases phaseUp K0 AB with ⟨j,J,n,N⟩|⟨j,J,n,N⟩
  · refine ⟨j,J,fun ⟨m,M⟩ => ?_⟩
    obtain ⟨x,X⟩ := RealGrid.supply (phase K A) (max n m)
    obtain ⟨y,Y⟩ := RealGrid.supply (phase K B) (max n m)
    exact (M x y (lower_cutoff (Nat.le_max_right ..) X) (lower_cutoff (Nat.le_max_right ..) Y)).1
      (N x y (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff (Nat.le_max_left ..) Y))
  · refine ⟨j,J,fun ⟨m,M⟩ => ?_⟩
    obtain ⟨x,X⟩ := RealGrid.supply (phase K A) (max n m)
    obtain ⟨y,Y⟩ := RealGrid.supply (phase K B) (max n m)
    exact (M x y (lower_cutoff (Nat.le_max_right ..) X) (lower_cutoff (Nat.le_max_right ..) Y)).2
      (N y x (lower_cutoff (Nat.le_max_left ..) Y) (lower_cutoff (Nat.le_max_left ..) X))

private theorem double {j : Int} (J : 0<j) : 0<2*j := Int.mul_pos (by decide) J

private theorem cutWindow {l u : Value} {T : Point} (L : T.L l) (U : T.U u) :
    HeightWindow l u T :=
  ⟨CutHost.asymm (CutHost.left.mpr L),CutHost.asymm (CutHost.right.mpr U)⟩

private theorem windowStock (l u : Value) :
    ∃ M : Int, 0<M ∧ ∀ T, HeightWindow l u T → EventualBound M (guess T) := by
  obtain ⟨M,MP,W⟩ := WeightedReal0420.namedBox l u
  exact ⟨M,MP,fun T H => by
    obtain ⟨n,N,_⟩ := W T T (RealExpConvergence0425.inside H) (RealExpConvergence0425.inside H)
    exact ⟨n,N⟩⟩

private theorem pointStock (T : Point) : ∃ M : Int, 0<M ∧ EventualBound M (guess T) := by
  obtain ⟨l,L⟩ := T.left
  obtain ⟨u,U⟩ := T.right
  obtain ⟨M,MP,H⟩ := windowStock l u
  exact ⟨M,MP,H T (cutWindow L U)⟩

private theorem conditional (K : Point) (l u : Value) {j : Int} (J : 0<j) :
    ∃ m : Int, 0<m ∧ (SeparatedZero K → ∀ T A B V : Point,
    HeightWindow l u T → HeightWindow l u A → HeightWindow l u B →
    less A B → law K T V →
    Close m (guess T) (guess A) → Close m (guess T) (guess B) →
    Close j (guess V) (secant (solution K) A B)) := by
  obtain ⟨a,b,W⟩ := phaseChart K l u
  obtain ⟨M,MP,KS⟩ := pointStock K
  obtain ⟨N,NP,ES⟩ := ExpUniformStocks0440.exponential a b
  have J2 := double J
  have J4 := double J2
  let k := UniformProductRule0440.productMod M N (2*(2*j))
  have KP : 0<k := UniformProductRule0440.productMod_pos MP NP J4
  obtain ⟨s,S,E⟩ := ExpSecantUniform0420.uniform a b KP
  obtain ⟨m,M,C⟩ := phaseContinuous K l u s S
  refine ⟨m,M,fun K0 T A B V HT HA HB AB HV CA CB => ?_⟩
  change V=point K (solution K T) at HV
  subst V
  have AP := phaseApart K0 AB
  have F := E (phase K T) (phase K A) (phase K B) (W T HT) (W A HA) (W B HB) AP
    (C T A HT HA CA) (C T B HT HB CB)
  have RK := RealGrid.ready K
  have R := ProductSecant0430.readyRate (RealGrid.ready (phase K A)) (RealGrid.ready (solution K A))
    (RealGrid.ready (phase K B)) (RealGrid.ready (solution K B)) (phaseUp K0 AB)
  have D := UniformProductRule0440.productClose MP NP J4 KS (ES (phase K T) (W T HT))
    (guess K) (ActualExpDerivative0415.secant (phase K A) (phase K B))
    (NamedContinuity.close_of_agree ⟨RK.2,RK.2⟩ KP) (NamedContinuity.reverse F)
  have G := NamedContinuity.join (IntegratingFactor0435.productReady RK R).1
    (NamedContinuity.close_of_agree (scaleRecode K0 AB) J4) D
  exact NamedContinuity.reverse (NamedContinuity.join (ProductPoint0405.ready K (solution K T)).1 G
    (NamedContinuity.close_of_agree (ProductPoint0405.nameAgree K (solution K T)) J2))

private theorem zeroLeft (T : Point) : point (rat (atom 0)) T = rat (atom 0) := by
  have R := ProductPoint0405.ready (rat (atom 0)) T
  have Z := RealGrid.ready (rat (atom 0))
  have E : Agree (samples (rat (atom 0)) T) (guess (rat (atom 0))) := by
    apply CofinalSameAgreement0215.agree R.2 Z.2
    intro n
    obtain ⟨x,X⟩ := RealGrid.supply T n
    exact ⟨_,_,ProductPoint0405.fromCoordinates (RealGrid.fixed (atom 0) n) X,
      RealGrid.fixed (atom 0) n,by simp only [Same,RealLinear.mul,atom,Int.one_mul,Int.mul_zero,Int.zero_mul]⟩
  have F := ProductPoint0405.nameAgree (rat (atom 0)) T
  exact IntegratingFactor0435.eqOfAgree (NamedGraph.trans R.1 ⟨F.2,F.1⟩ E)

private theorem zeroCase {T A B V : Point} (AB : less A B) (G : law (rat (atom 0)) T V)
    {j : Int} (J : 0<j) : Close j (guess V) (secant (solution (rat (atom 0))) A B) := by
  have U (X : Point) : solution (rat (atom 0)) X = rat (atom 1) := by
    unfold solution phase
    rw [zeroLeft]
    exact CutHost.extensional _ _ ExponentialIVP0425.atZero
  have HV : V = rat (atom 0) := G.trans (zeroLeft _)
  have E : secant (solution (rat (atom 0))) A B =
      SignedQuotient.rate (guess A) (guess (rat (atom 1))) (guess B) (guess (rat (atom 1))) := by
    simp only [secant,U]
  rw [HV,E]
  have H := WindowRate.wide AB
  have R := ProductSecant0430.readyRate (RealGrid.ready A) (RealGrid.ready (rat (atom 1)))
    (RealGrid.ready B) (RealGrid.ready (rat (atom 1))) (.inl H)
  apply CofinalSameAgreement0215.close (RealGrid.ready (rat (atom 0))).2 R.2 _ J
  intro n
  obtain ⟨k,K,i,I⟩ := H
  obtain ⟨a,A0⟩ := RealGrid.supply A (max n i)
  obtain ⟨b,B0⟩ := RealGrid.supply B (max n i)
  have D := RelationalTail.pos K (I a b (lower_cutoff (Nat.le_max_right ..) A0) (lower_cutoff (Nat.le_max_right ..) B0))
  refine ⟨atom 0,atom 0,RealGrid.fixed (atom 0) n,SignedQuotient.late.mpr
    ⟨a,atom 1,b,atom 1,lower_cutoff (Nat.le_max_left ..) A0,RealGrid.fixed (atom 1) n,
      lower_cutoff (Nat.le_max_left ..) B0,RealGrid.fixed (atom 1) n,Int.ne_of_lt D,?_⟩,rfl⟩
  simp only [Same,area,atom,add,AdjacentSplice.plus,neg,Int.mul_zero,Int.zero_mul]
  simp

/-- Use guarded comparison at stronger accuracy to handle a completed
    coefficient without deciding its order with respect to zero.
    Cut tightness is used inside each finite separation contradiction,
    never to pick an order branch or an arithmetic cutoff. -/
private theorem bySigns (K : Point) {F G : Family} (RF : Ready F) (RG : Ready G)
    {j : Int} (J : 0<j)
    (H : SeparatedZero K → Close (2*(2*j)) F G)
    (Z : K = rat (atom 0) → Close (2*(2*j)) F G) : Close j F G := by
  have J2 := double J
  have J4 := double J2
  obtain ⟨n,N⟩ := NamedContinuity.close_of_agree (show Agree F F from ⟨RF.2,RF.2⟩) J2
  obtain ⟨m,M⟩ := NamedContinuity.close_of_agree (show Agree G G from ⟨RG.2,RG.2⟩) J4
  refine ⟨max n m,fun x y X Y => ?_⟩
  have repl (W : Close (2*(2*j)) F G) : Near j x y := by
    obtain ⟨i,I⟩ := W
    obtain ⟨v,V⟩ := RF.1 (max (max n m) i)
    obtain ⟨w,W⟩ := RG.1 (max (max n m) i)
    have NV : n≤max (max n m) i := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
    have MW : m≤max (max n m) i := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
    exact TubeAtlas.near_join (N x v (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff NV V))
      (TubeAtlas.near_join (I v w (lower_cutoff (Nat.le_max_right ..) V) (lower_cutoff (Nat.le_max_right ..) W))
        (M w y (lower_cutoff MW W) (lower_cutoff (Nat.le_max_right ..) Y)))
  have contradiction {P : Prop} (F0 : Near j x y → ¬P) (K0 : P) : False := by
    have L : ¬less K (rat (atom 0)) := fun L => F0 (repl (H (.inr L))) K0
    have R : ¬less (rat (atom 0)) K := fun R => F0 (repl (H (.inl R))) K0
    exact F0 (repl (Z (CutHost.extensional _ _ (CutHost.tight L R)))) K0
  exact ⟨contradiction (fun E => E.1),contradiction (fun E => E.2)⟩

theorem uniform (K : Point) (l u : Value) : UniformDerivative (law K) (solution K) l u := by
  intro j J
  obtain ⟨m,M,H⟩ := conditional K l u (double (double J))
  refine ⟨m,M,fun T A B V HT HA HB AB V0 TA TB => ?_⟩
  have S := ProductSecant0430.readyRate (RealGrid.ready A) (RealGrid.ready (solution K A))
    (RealGrid.ready B) (RealGrid.ready (solution K B)) (.inl (WindowRate.wide AB))
  exact bySigns K (RealGrid.ready V) S J (fun S => H S T A B V HT HA HB AB V0 TA TB)
    (fun E => by subst K; exact zeroCase AB V0 (double (double J)))

#print axioms zeroCase
#print axioms bySigns
#print axioms uniform
end CoefficientPole.ScalarExpAll0445
