import GenericUniformFTC0430
import IntegratingFactor0435
set_option autoImplicit false

namespace CoefficientPole.UniformProductRule0440
open ModulusZone (Value)
open CutHost (Point less name)
open RelationalTail (Family Late lower_cutoff)
open NamedGraph (Agree)
open CalibrationCharacterization (Ready)
open MetricChart (Close)
open MovingWindow (Near)
open FiniteIntervalBounds (Bounded)
open RealGrid (guess)
open RealTagTree0420 (Graph)
open GenericUniformFTC0430 (UniformDerivative secant)
open ExpUniform0420 (HeightWindow)
open ProductPoint0405 (point samples)
open ExponentialProduct0405 (addPoint)
open PiecewiseMesh (pair)
open SignedOrderCore (weak)
local notation "mulF" => RealLinear.product

def EventualBound (M : Int) (F : Family) : Prop :=
  ∃ i : Nat, ∀ x, Late F i x → Bounded M x

def OnBound (M : Int) (F : Point → Point) (l u : Value) : Prop :=
  ∀ T, HeightWindow l u T → EventualBound M (guess (F T))

def GraphBound (M : Int) (G : Graph) (l u : Value) : Prop :=
  ∀ T V, HeightWindow l u T → G T V → EventualBound M (guess V)

def UniformContinuous (F : Point → Point) (l u : Value) : Prop :=
  ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ A B,
    HeightWindow l u A → HeightWindow l u B → Close m (guess A) (guess B) →
    Close j (guess (F A)) (guess (F B))

def productMod (M N j : Int) : Int := 1+((2*j)*(N+1)+(2*j)*M)

theorem productMod_pos {M N j : Int} (MP : 0<M) (NP : 0<N) (J : 0<j) :
    0<productMod M N j := by
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  have A : 0<(2*j)*(N+1) := Int.mul_pos J2 (Int.add_pos NP (by decide))
  have B : 0<(2*j)*M := Int.mul_pos J2 MP
  unfold productMod
  omega

private theorem enlarge {x y : Value} {M : Int} (B : Bounded M y) (H : Near 1 x y) :
    Bounded (M+1) x := by
  obtain ⟨L,U⟩ := B
  change (-M)*y.d≤y.v*1 at L
  change y.v*1≤M*y.d at U
  rw [Int.mul_one] at L U
  have A := Int.lt_of_not_ge H.1
  have C := Int.lt_of_not_ge H.2
  change 1*(y.v*x.d-x.v*y.d)<x.d*y.d at A
  change 1*(x.v*y.d-y.v*x.d)<y.d*x.d at C
  simp only [Int.one_mul,Int.mul_comm y.d x.d] at A C
  have E := Int.mul_le_mul_of_nonneg_right L (weak x.pos)
  have F := Int.mul_le_mul_of_nonneg_right U (weak x.pos)
  have EN : -(M*(x.d*y.d))≤y.v*x.d := by
    rw [←Int.neg_mul,Int.mul_comm x.d y.d,←Int.mul_assoc]
    exact E
  have FN : y.v*x.d≤M*(x.d*y.d) := by
    simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using F
  constructor
  · change (-(M+1))*x.d ≤ x.v*1
    rw [Int.mul_one]
    apply Int.le_of_mul_le_mul_right _ y.pos
    rw [Int.mul_assoc,Int.neg_mul,Int.add_mul,Int.one_mul,Int.neg_add]
    omega
  · change x.v*1 ≤ (M+1)*x.d
    rw [Int.mul_one]
    apply Int.le_of_mul_le_mul_right _ y.pos
    simp only [Int.add_mul,Int.one_mul,Int.mul_assoc]
    omega

/-- A shared stock determines one explicit product modulus; the
    eventual sampling cutoffs may still differ for each particular name. -/
theorem productClose {A B : Family} {M N j : Int}
    (MP : 0<M) (NP : 0<N) (J : 0<j)
    (A0 : EventualBound M A) (B0 : EventualBound N B) :
    ∀ F G : Family, Close (productMod M N j) F A → Close (productMod M N j) G B →
      Close j (mulF F G) (mulF A B) := by
  let a := (2*j)*(N+1)
  let b := (2*j)*M
  have P0 : 0<2*j := Int.mul_pos (by decide) J
  have AP : 0<a := Int.mul_pos P0 (Int.add_pos NP (by decide))
  have BP : 0<b := Int.mul_pos P0 MP
  let k := 1+(a+b)
  have KP : 0<k := by dsimp [k]; omega
  have ka : a≤k := by dsimp [k]; omega
  have kb : b≤k := by dsimp [k]; omega
  have k0 : 1≤k := by dsimp [k]; omega
  intro F G X Y
  obtain ⟨i,I⟩ := A0
  obtain ⟨l,L⟩ := B0
  obtain ⟨d,D⟩ := NamedContinuity.clip AP ka X
  obtain ⟨e,E⟩ := NamedContinuity.clip BP kb Y
  obtain ⟨h,H⟩ := NamedContinuity.clip (by decide : (0:Int)<1) k0 Y
  let t := max (max d e) (max h (max i l))
  have td : d≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have te : e≤t := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have th : h≤t := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have ti : i≤t := Nat.le_trans (Nat.le_max_left ..)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  have tl : l≤t := Nat.le_trans (Nat.le_max_right ..)
    (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
  refine ⟨t,?_⟩
  rintro _ _ ⟨s,S,f,g,HF,HG,rfl⟩ ⟨z,Z,u,v,UA,VB,rfl⟩
  exact FiniteProductModulus.bounded_product_near J
    (I u (lower_cutoff (Nat.le_trans ti Z) UA))
    (enlarge (L v (lower_cutoff (Nat.le_trans tl Z) VB))
      (H g v (lower_cutoff (Nat.le_trans th S) HG) (lower_cutoff (Nat.le_trans th Z) VB)))
    (D f u (lower_cutoff (Nat.le_trans td S) HF) (lower_cutoff (Nat.le_trans td Z) UA))
    (E g v (lower_cutoff (Nat.le_trans te S) HG) (lower_cutoff (Nat.le_trans te Z) VB))


def primitive (P Q : Point → Point) (T : Point) : Point := point (P T) (Q T)

def graph (G H : Graph) (P Q : Point → Point) (T V : Point) : Prop :=
  ∃ W Z, G T W ∧ H T Z ∧ V = addPoint (point W (Q T)) (point (P T) Z)

private theorem sumGuess (A B : Point) :
    Agree (pair (guess A) (guess B)) (guess (addPoint A B)) := by
  have EA := CompletedExpContinuity0415.nameGuess A
  have EB := CompletedExpContinuity0415.nameGuess B
  have W := DirectedWindowCalculus.pair_agree
    (show Agree (guess A) (name A) from ⟨EA.2,EA.1⟩)
    (show Agree (guess B) (name B) from ⟨EB.2,EB.1⟩)
  exact NamedGraph.trans (ExponentialProduct0405.sumReady A B).1 W
    (NamedGraph.trans (CutHost.name_exact (addPoint A B)).1
      (ExponentialProduct0405.sumRead A B) (CompletedExpContinuity0415.nameGuess (addPoint A B)))

private theorem secantRead (P Q : Point → Point) {A B : Point} (AB : less A B) :
    Agree (secant (primitive P Q) A B)
      (ProductSecant0430.rightSide (guess A) (guess B) (guess (P A)) (guess (P B)) (guess (Q A)) (guess (Q B))) := by
  have RA := RealGrid.ready A
  have RB := RealGrid.ready B
  have PA := RealGrid.ready (P A)
  have PB := RealGrid.ready (P B)
  have QA := RealGrid.ready (Q A)
  have QB := RealGrid.ready (Q B)
  have LA := ProductPoint0405.nameAgree (P A) (Q A)
  have LB := ProductPoint0405.nameAgree (P B) (Q B)
  have MA := ProductPoint0405.ready (P A) (Q A)
  have MB := ProductPoint0405.ready (P B) (Q B)
  have D := WindowRate.wide AB
  have E := SignedSecantRecode0415.positive RA (RealGrid.ready (primitive P Q A)) RB
    (RealGrid.ready (primitive P Q B)) RA MA RB MB D
    ⟨RA.2,RA.2⟩ ⟨LA.2,LA.1⟩ ⟨RB.2,RB.2⟩ ⟨LB.2,LB.1⟩
  exact NamedGraph.trans (ProductSecant0430.readyRate RA MA RB MB (.inl D)).1 E
    (ProductSecant0430.agrees RA RB PA PB QA QB (.inl D))

/-- Uniform product rule for completed primitives with shared stock.
    A single modulus controls all centers and both moving endpoints;
    no width-dependent bound on a denominator or private stock chosen
    at the center appears. -/
theorem uniform {G H : Graph} {P Q : Point → Point} {l u : Value} {M : Int}
    (MP : 0<M) (P0 : OnBound M P l u) (Q0 : OnBound M Q l u)
    (GW : GraphBound M G l u) (HZ : GraphBound M H l u)
    (PC : UniformContinuous P l u) (QC : UniformContinuous Q l u)
    (DP : UniformDerivative G P l u) (DQ : UniformDerivative H Q l u) :
    UniformDerivative (graph G H P Q) (primitive P Q) l u := by
  intro j J
  have J2 : 0<2*j := Int.mul_pos (by decide) J
  have J4 : 0<2*(2*j) := Int.mul_pos (by decide) J2
  have J8 : 0<2*(2*(2*j)) := Int.mul_pos (by decide) J4
  let k := productMod M M (2*(2*(2*j)))
  have K : 0<k := productMod_pos MP MP J8
  obtain ⟨p,PP,PD⟩ := DP k K
  obtain ⟨q,QP,QD⟩ := DQ k K
  obtain ⟨s,SP,PS⟩ := PC k K
  obtain ⟨t,TP,QT⟩ := QC k K
  let m := max (max p q) (max s t)
  have PM : p≤m := Int.le_trans (Int.le_max_left ..) (Int.le_max_left ..)
  have QM : q≤m := Int.le_trans (Int.le_max_right ..) (Int.le_max_left ..)
  have SM : s≤m := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have TM : t≤m := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  refine ⟨m,Int.lt_of_lt_of_le PP PM,fun T A B V XT XA XB AB ⟨W,Z,G0,H0,V0⟩ TA TB => ?_⟩
  subst V
  have E1 := NamedContinuity.reverse (PD T A B W XT XA XB AB G0
    (NamedContinuity.clip PP PM TA) (NamedContinuity.clip PP PM TB))
  have E2 := NamedContinuity.reverse (QD T A B Z XT XA XB AB H0
    (NamedContinuity.clip QP QM TA) (NamedContinuity.clip QP QM TB))
  have XP := NamedContinuity.reverse (PS T A XT XA (NamedContinuity.clip SP SM TA))
  have XQ := NamedContinuity.reverse (QT T B XT XB (NamedContinuity.clip TP TM TB))
  have L := productClose MP MP J8 (GW T W XT G0) (Q0 T XT) _ _ E1 XQ
  have R := productClose MP MP J8 (P0 T XT) (HZ T Z XT H0) _ _ XP E2
  have B0 := CompletedLogProductTransfer0405.pairClose L R
  have S1 := ProductSecant0430.readyRate (RealGrid.ready A) (RealGrid.ready (P A))
    (RealGrid.ready B) (RealGrid.ready (P B)) (.inl (WindowRate.wide AB))
  have S2 := ProductSecant0430.readyRate (RealGrid.ready A) (RealGrid.ready (Q A))
    (RealGrid.ready B) (RealGrid.ready (Q B)) (.inl (WindowRate.wide AB))
  have NS := PiecewiseMesh.supply.mpr
    ⟨RealLinear.supply (RealLinear.center _ _) S1.1 (RealGrid.supply (Q B)),
     RealLinear.supply (RealLinear.center _ _) (RealGrid.supply (P A)) S2.1⟩
  have BA := NamedContinuity.join NS
    (NamedContinuity.close_of_agree (secantRead P Q AB) J4) B0
  have D := DirectedWindowCalculus.pair_agree
    (ProductPoint0405.nameAgree W (Q T)) (ProductPoint0405.nameAgree (P T) Z)
  have NT := PiecewiseMesh.supply.mpr
    ⟨RealGrid.supply (point W (Q T)),RealGrid.supply (point (P T) Z)⟩
  have E := NamedGraph.trans NT D (sumGuess (point W (Q T)) (point (P T) Z))
  have NW := PiecewiseMesh.supply.mpr
    ⟨(ProductPoint0405.ready W (Q T)).1,(ProductPoint0405.ready (P T) Z).1⟩
  exact NamedContinuity.reverse
    (NamedContinuity.join NW BA (NamedContinuity.close_of_agree E J2))

#print axioms productClose
#print axioms secantRead
#print axioms uniform
end CoefficientPole.UniformProductRule0440
