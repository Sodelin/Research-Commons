import UniformProductRule0440
import ExpUniformStocks0440
import CompletedDifferenceFactors0410
import CompletedPointApart0415
import ExponentialIVP0425
set_option autoImplicit false
namespace CoefficientPole.ScalarExpODE0445
open ModulusZone (Value)
open CutHost (Point less rat)
open RelationalTail (Family Late Lower Upper Sep lower_cutoff)
open NamedGraph (Agree constant)
open MetricChart (Close)
open AnchoredMean (Up)
open RealGrid (guess)
open MovingWindow (atom)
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

def phase (K T : Point) : Point := point K T
def solution (K T : Point) : Point := exp (phase K T)
def law (K : Point) (T V : Point) : Prop := V = point K (solution K T)
def SeparatedZero (K : Point) : Prop := less (rat (atom 0)) K ∨ less K (rat (atom 0))

private theorem dr {A B : Family} (X : Ready A) (Y : Ready B) : Ready (difference A B) :=
  ⟨PrimitiveIncrement.supply X.1 Y.1,PrimitiveIncrement.below X.2 Y.2⟩

private theorem zeroLeft {j : Int} {x : Value} : Sep j (atom 0) x ↔ x.d≤j*x.v := by
  simp only [RelationalTail.Sep,atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.sub_zero]

private theorem zeroRight {j : Int} {x : Value} : Sep j x (atom 0) ↔ x.d≤j*(-x.v) := by
  simp only [RelationalTail.Sep,atom,Int.one_mul,Int.mul_one,Int.zero_mul,Int.zero_sub]

private theorem leftDifference {j : Int} {x y : Value} :
    Sep j (atom 0) (add y (neg x)) ↔ Sep j x y := by
  rw [zeroLeft]
  change y.d*x.d≤j*(y.v*x.d+(-x.v)*y.d) ↔ x.d*y.d≤j*(y.v*x.d-x.v*y.d)
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.mul_comm y.d x.d]

private theorem rightDifference {j : Int} {x y : Value} :
    Sep j (add x (neg y)) (atom 0) ↔ Sep j x y := by
  rw [zeroRight]
  change x.d*y.d≤j*(-(x.v*y.d+(-y.v)*x.d)) ↔ x.d*y.d≤j*(y.v*x.d-x.v*y.d)
  rw [Int.neg_mul,←Int.sub_eq_add_neg,Int.neg_sub]

private theorem upFromDiff {X Y : Family} (B : Lower (difference Y X) (atom 0)) : Up X Y := by
  obtain ⟨k,K,n,N⟩ := B
  exact ⟨k,K,n,fun x y X Y => leftDifference.mp
    (N _ (PrimitiveIncrement.late.mpr ⟨y,x,Y,X,rfl⟩))⟩

private theorem lowerDiff {X Y : Family} (H : Up X Y) : Lower (difference Y X) (atom 0) := by
  obtain ⟨k,K,n,N⟩ := H
  refine ⟨k,K,n,fun z Z => ?_⟩
  obtain ⟨y,x,Y,X,rfl⟩ := PrimitiveIncrement.late.mp Z
  exact leftDifference.mpr (N x y X Y)

private theorem upperDiff {X Y : Family} (H : Up X Y) : Upper (difference X Y) (atom 0) := by
  obtain ⟨k,K,n,N⟩ := H
  refine ⟨k,K,n,fun z Z => ?_⟩
  obtain ⟨x,y,X,Y,rfl⟩ := PrimitiveIncrement.late.mp Z
  exact rightDifference.mpr (N x y X Y)

private theorem positiveProduct {F G : Family}
    (H : (Lower F (atom 0) ∧ Lower G (atom 0)) ∨ (Upper F (atom 0) ∧ Upper G (atom 0))) :
    Lower (prod F G) (atom 0) := by
  have lift {i j : Int} (_I : 0<i) (_J : 0<j) {x y : Value} {v w : Int}
      (A : x.d≤i*v) (B : y.d≤j*w) (E : x.v*y.v=v*w) : Sep (i*j) (atom 0) (mul x y) := by
    have VP : 0<i*v := Int.lt_of_lt_of_le x.pos A
    have EN := Int.le_trans (Int.mul_le_mul_of_nonneg_right A (Int.le_of_lt y.pos))
      (Int.mul_le_mul_of_nonneg_left B (Int.le_of_lt VP))
    apply zeroLeft.mpr
    change x.d*y.d≤(i*j)*(x.v*y.v)
    rw [E]
    simpa only [Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] using EN
  rcases H with ⟨⟨i,I,n,N⟩,⟨j,J,m,M⟩⟩|⟨⟨i,I,n,N⟩,⟨j,J,m,M⟩⟩
  · refine ⟨i*j,Int.mul_pos I J,max n m,fun z Z => ?_⟩
    obtain ⟨x,y,X,Y,E⟩ := (RealLinear.center _ _).unpack _ z Z
    exact GaugeReplay.carrySep rfl E.symm (lift I J
      (zeroLeft.mp (N _ (lower_cutoff (Nat.le_max_left ..) X)))
      (zeroLeft.mp (M _ (lower_cutoff (Nat.le_max_right ..) Y))) rfl)
  · refine ⟨i*j,Int.mul_pos I J,max n m,fun z Z => ?_⟩
    obtain ⟨x,y,X,Y,E⟩ := (RealLinear.center _ _).unpack _ z Z
    exact GaugeReplay.carrySep rfl E.symm (lift I J
      (zeroRight.mp (N _ (lower_cutoff (Nat.le_max_left ..) X)))
      (zeroRight.mp (M _ (lower_cutoff (Nat.le_max_right ..) Y))) (Int.neg_mul_neg ..).symm)

theorem phaseDifference (K A B : Point) :
    Agree (difference (guess (phase K B)) (guess (phase K A)))
      (prod (guess K) (difference (guess B) (guess A))) := by
  have D := PrimitiveIncrement.congr
    (show Agree (guess (phase K B)) (samples K B) from
      let E := ProductPoint0405.nameAgree K B; ⟨E.2,E.1⟩)
    (show Agree (guess (phase K A)) (samples K A) from
      let E := ProductPoint0405.nameAgree K A; ⟨E.2,E.1⟩)
  exact NamedGraph.trans (PrimitiveIncrement.supply (ProductPoint0405.ready K B).1
    (ProductPoint0405.ready K A).1) D
    (CompletedDifferenceFactors0410.factor (RealGrid.ready K) (RealGrid.ready B) (RealGrid.ready A))

theorem phaseUp {K A B : Point} (K0 : SeparatedZero K) (AB : less A B) :
    Up (guess (phase K A)) (guess (phase K B)) ∨ Up (guess (phase K B)) (guess (phase K A)) := by
  have U := WindowRate.wide AB
  have RK := RealGrid.ready K
  have RA := RealGrid.ready A
  have RB := RealGrid.ready B
  rcases K0 with K0|K0
  · have K1 := RealGrid.lower (CutHost.left.mp K0)
    have P := positiveProduct (.inl ⟨K1,lowerDiff U⟩)
    exact .inl (upFromDiff (RelationalTail.lower_transfer
      (IntegratingFactor0435.productReady RK (dr RB RA)).1 (phaseDifference K A B).2 P))
  · have K1 := RealGrid.upper (CutHost.right.mp K0)
    have P := positiveProduct (.inr ⟨K1,upperDiff U⟩)
    exact .inr (upFromDiff (RelationalTail.lower_transfer
      (IntegratingFactor0435.productReady RK (dr RA RB)).1 (phaseDifference K B A).2 P))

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

#print axioms phaseDifference
#print axioms phaseUp

private theorem scaleArea (c x y z : Value) :
    Same (area x y (mul c z)) (area (mul c x) (mul c y) z) := by
  simp only [Same,area,RealLinear.mul,AdjacentSplice.delta,Int.mul_sub,Int.sub_mul,
    Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]

theorem scaleRecode {K A B : Point} (K0 : SeparatedZero K) (AB : less A B) :
    Agree (secant (solution K) A B)
      (prod (guess K) (ActualExpDerivative0415.secant (phase K A) (phase K B))) := by
  have RK := RealGrid.ready K
  have RA := RealGrid.ready A
  have RB := RealGrid.ready B
  have RPA := ProductPoint0405.ready K A
  have RPB := ProductPoint0405.ready K B
  have GPA := RealGrid.ready (phase K A)
  have GPB := RealGrid.ready (phase K B)
  have FA := RealGrid.ready (solution K A)
  have FB := RealGrid.ready (solution K B)
  have LA := ProductPoint0405.nameAgree K A
  have LB := ProductPoint0405.nameAgree K B
  have U := WindowRate.wide AB
  have UP := phaseUp K0 AB
  have US := UP.imp (fun H => SignedSecantRecode0415.up GPA.1 GPB.1 H ⟨LA.2,LA.1⟩ ⟨LB.2,LB.1⟩)
    (fun H => SignedSecantRecode0415.up GPB.1 GPA.1 H ⟨LB.2,LB.1⟩ ⟨LA.2,LA.1⟩)
  have C := SignedSecantRecode0415.either RPA FA RPB FB GPA FA GPB FB US LA ⟨FA.2,FA.2⟩ LB ⟨FB.2,FB.2⟩
  let S := SignedQuotient.rate (samples K A) (guess (solution K A)) (samples K B) (guess (solution K B))
  have SR : Ready S := ProductSecant0430.readyRate RPA FA RPB FB US
  have AR := ProductSecant0430.readyRate RA FA RB FB (.inl U)
  have TR := ProductSecant0430.readyRate GPA FA GPB FB UP
  have TRP := IntegratingFactor0435.productReady RK TR
  have G (i : Nat) : ∃ c x y f g : Value, Late (guess K) i c ∧ Late (guess A) i x ∧
      Late (guess B) i y ∧ Late (guess (solution K A)) i f ∧ Late (guess (solution K B)) i g ∧
      ¬Same x y ∧ ¬Same (mul c x) (mul c y) := by
    obtain ⟨j,J,m,M⟩ := U
    rcases US with ⟨k,K,n,N⟩|⟨k,K,n,N⟩
    all_goals
      let t := max i (max m n)
      have IT : i≤t := Nat.le_max_left ..
      have MT : m≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
      have NT : n≤t := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
      obtain ⟨c,C⟩ := RK.1 t
      obtain ⟨x,X⟩ := RA.1 t
      obtain ⟨y,Y⟩ := RB.1 t
      obtain ⟨f,F⟩ := FA.1 i
      obtain ⟨g,G⟩ := FB.1 i
      have XY := RelationalTail.pos J (M x y (lower_cutoff MT X) (lower_cutoff MT Y))
      refine ⟨c,x,y,f,g,lower_cutoff IT C,lower_cutoff IT X,lower_cutoff IT Y,F,G,
        fun E => Int.ne_of_lt XY E,?_⟩
      have CX := ProductPoint0405.fromCoordinates (lower_cutoff NT C) (lower_cutoff NT X)
      have CY := ProductPoint0405.fromCoordinates (lower_cutoff NT C) (lower_cutoff NT Y)
    · exact fun E => Int.ne_of_lt (RelationalTail.pos K (N _ _ CX CY)) E
    · exact fun E => Int.ne_of_lt (RelationalTail.pos K (N _ _ CY CX)) E.symm
  have W : Agree (secant (solution K) A B) (prod (guess K) S) := by
    apply CofinalSameAgreement0215.agree AR.2 (IntegratingFactor0435.productReady RK SR).2
    intro i
    obtain ⟨c,x,y,f,g,C0,X,Y,F,G,N,M⟩ := G i
    let z := ProductSecant0430.divided (mul c x) (mul c y) f g
    have E := ProductSecant0430.area_exact (mul c x) (mul c y) f g M
    have U0 : Late S i z := SignedQuotient.late.mpr ⟨_,f,_,g,
      ProductPoint0405.fromCoordinates C0 X,F,ProductPoint0405.fromCoordinates C0 Y,G,M,E⟩
    have V0 : Late (secant (solution K) A B) i (mul c z) := SignedQuotient.late.mpr
      ⟨x,f,y,g,X,F,Y,G,N,AdjacentSplice.same_trans (scaleArea c x y z) E⟩
    exact ⟨_,_,V0,(RealLinear.center _ _).pack i c z C0 U0,rfl⟩
  have Z := IntegratingFactor0435.productCongr RK SR RK TR ⟨RK.2,RK.2⟩ C
  exact NamedGraph.trans (IntegratingFactor0435.productReady RK SR).1 W Z

#print axioms scaleRecode

open UniformProductRule0440 (EventualBound UniformContinuous)
open FiniteIntervalBounds (Bounded)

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

private theorem absBound {M : Int} {x : Value} (X : Bounded M x) :
    Int.ofNat x.v.natAbs≤M*x.d := by
  change (↑x.v.natAbs:Int) ≤ M*x.d
  obtain ⟨L,U⟩ := X
  change (-M)*x.d≤x.v*1 at L
  change x.v*1≤M*x.d at U
  rw [Int.mul_one,Int.neg_mul] at L
  rw [Int.mul_one] at U
  by_cases H : 0≤x.v
  · simpa only [Int.natAbs_of_nonneg H] using U
  · have N : 0≤-x.v := Int.neg_nonneg_of_nonpos (Int.le_of_lt (Int.lt_of_not_ge H))
    have E := Int.natAbs_of_nonneg N
    rw [Int.natAbs_neg] at E
    rw [E]
    omega

private theorem mulBound {M N : Int} {x y : Value} (X : Bounded M x) (Y : Bounded N y) :
    Bounded (M*N) (mul x y) := by
  have A := absBound X
  have B := absBound Y
  have NN : 0≤M*x.d := Int.le_trans (Int.ofNat_zero_le _) A
  have V := Int.le_trans (Int.mul_le_mul_of_nonneg_right A (Int.ofNat_zero_le _))
    (Int.mul_le_mul_of_nonneg_left B NN)
  have R : Int.ofNat (x.v*y.v).natAbs≤(M*N)*(x.d*y.d) := by
    rw [Int.natAbs_mul]
    change (↑(x.v.natAbs*y.v.natAbs):Int)≤_
    rw [Int.ofNat_mul]
    simpa only [Int.mul_comm,Int.mul_left_comm,Int.mul_assoc] using V
  have R1 : x.v*y.v≤Int.ofNat (x.v*y.v).natAbs := Int.le_natAbs
  have R2 : -(x.v*y.v)≤Int.ofNat (x.v*y.v).natAbs := by
    simpa only [Int.natAbs_neg] using (Int.le_natAbs (a:=-(x.v*y.v)))
  constructor
  · change (-(M*N))*(x.d*y.d)≤(x.v*y.v)*1
    rw [Int.neg_mul,Int.mul_one]
    omega
  · change (x.v*y.v)*1≤(M*N)*(x.d*y.d)
    rw [Int.mul_one]
    omega

private theorem stockProduct {M N : Int} {F G : Family}
    (X : EventualBound M F) (Y : EventualBound N G) : EventualBound (M*N) (prod F G) := by
  obtain ⟨n,I⟩ := X
  obtain ⟨m,J⟩ := Y
  refine ⟨max n m,fun z Z => ?_⟩
  obtain ⟨x,y,X,Y,E⟩ := (RealLinear.center _ _).unpack _ z Z
  have H := mulBound (I x (lower_cutoff (Nat.le_max_left ..) X)) (J y (lower_cutoff (Nat.le_max_right ..) Y))
  exact ⟨GaugeReplay.carryLe rfl E.symm H.1,GaugeReplay.carryLe E.symm rfl H.2⟩

private theorem outside {F : Family} {M : Int} (H : EventualBound M F) :
    Lower F (atom (-(M+1))) ∧ Upper F (atom (M+1)) := by
  obtain ⟨n,N⟩ := H
  constructor
  · refine ⟨1,by decide,n,fun x X => ?_⟩
    have A := (N x X).1
    change (-M)*x.d≤x.v*1 at A
    change 1*x.d≤1*(x.v*1-(-(M+1))*x.d)
    rw [Int.mul_one,Int.neg_mul] at A
    simp only [Int.one_mul,Int.mul_one,Int.neg_mul,Int.add_mul] 
    omega
  · refine ⟨1,by decide,n,fun x X => ?_⟩
    have A := (N x X).2
    change x.v*1≤M*x.d at A
    change x.d*1≤1*((M+1)*x.d-x.v*1)
    simp only [Int.one_mul,Int.mul_one,Int.add_mul] at A ⊢
    omega

theorem phaseChart (K : Point) (l u : Value) :
    ∃ p q : Value, ∀ T, HeightWindow l u T → HeightWindow p q (phase K T) := by
  obtain ⟨M,_,B⟩ := pointStock K
  obtain ⟨N,_,H⟩ := windowStock l u
  refine ⟨atom (-(M*N+1)),atom (M*N+1),fun T W => ?_⟩
  have ⟨L,U⟩ := outside (stockProduct B (H T W))
  have C := ProductPoint0405.nameAgree K T
  have SR := (ProductPoint0405.ready K T).1
  have SP := RealGrid.supply (phase K T)
  exact cutWindow
    ((RealGrid.tests (phase K T) _).1.mp ((FixedSorted.both SR SP C _).1.mp L))
    ((RealGrid.tests (phase K T) _).2.mp ((FixedSorted.both SR SP C _).2.mp U))

theorem phaseContinuous (K : Point) (l u : Value) : UniformContinuous (phase K) l u := by
  obtain ⟨M,MP,Q⟩ := pointStock K
  obtain ⟨N,NP,W⟩ := windowStock l u
  intro j J
  have J2 := double J
  have J4 := double J2
  have K0 := UniformProductRule0440.productMod_pos MP NP J4
  refine ⟨_,K0,fun A B HA HB C => ?_⟩
  have D := UniformProductRule0440.productClose MP NP J4 Q (W B HB)
    (guess K) (guess A) (NamedContinuity.close_of_agree
      (show Agree (guess K) (guess K) from let C := (RealGrid.ready K).2; ⟨C,C⟩) K0) C
  have EA := ProductPoint0405.nameAgree K A
  have EB := ProductPoint0405.nameAgree K B
  have F := NamedContinuity.join (ProductPoint0405.ready K A).1
    (NamedContinuity.reverse (NamedContinuity.close_of_agree EA J4)) D
  exact NamedContinuity.join (ProductPoint0405.ready K B).1 F (NamedContinuity.close_of_agree EB J2)

theorem uniform {K : Point} (K0 : SeparatedZero K) (l u : Value) :
    UniformDerivative (law K) (solution K) l u := by
  obtain ⟨a,b,W⟩ := phaseChart K l u
  obtain ⟨M,MP,KS⟩ := pointStock K
  obtain ⟨N,NP,ES⟩ := ExpUniformStocks0440.exponential a b
  intro j J
  have J2 := double J
  have J4 := double J2
  let k := UniformProductRule0440.productMod M N (2*(2*j))
  have KP : 0<k := UniformProductRule0440.productMod_pos MP NP J4
  obtain ⟨s,S,E⟩ := ExpSecantUniform0420.uniform a b KP
  obtain ⟨m,M,C⟩ := phaseContinuous K l u s S
  refine ⟨m,M,fun T A B V HT HA HB AB HV CA CB => ?_⟩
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

theorem zeroPhase (K : Point) : phase K (rat (atom 0)) = rat (atom 0) := by
  have R := ProductPoint0405.ready K (rat (atom 0))
  have Z := RealGrid.ready (rat (atom 0))
  have E : Agree (samples K (rat (atom 0))) (guess (rat (atom 0))) := by
    apply CofinalSameAgreement0215.agree R.2 Z.2
    intro n
    obtain ⟨x,X⟩ := RealGrid.supply K n
    exact ⟨_,_,ProductPoint0405.fromCoordinates X (RealGrid.fixed (atom 0) n),
      RealGrid.fixed (atom 0) n,by simp only [Same,RealLinear.mul,atom,Int.mul_one,Int.mul_zero,Int.zero_mul]⟩
  have F := ProductPoint0405.nameAgree K (rat (atom 0))
  exact IntegratingFactor0435.eqOfAgree (NamedGraph.trans R.1 ⟨F.2,F.1⟩ E)

theorem initial (K : Point) : CutHost.Same (solution K (rat (atom 0))) (rat (atom 1)) := by
  unfold solution
  rw [zeroPhase]
  exact ExponentialIVP0425.atZero

#print axioms phaseContinuous
#print axioms phaseChart
#print axioms uniform
#print axioms initial
end CoefficientPole.ScalarExpODE0445
