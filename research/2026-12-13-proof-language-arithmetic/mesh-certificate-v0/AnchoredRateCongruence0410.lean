import CompletedLogDifference0400
import WindowRate
set_option autoImplicit false
namespace CoefficientPole.AnchoredRateCongruence0410
open ModulusZone (Value)
open RelationalTail (Family Late Cauchy Supply lower_cutoff Sep)
open CalibrationCharacterization (Ready)
open NamedGraph (Agree constant)
open MovingWindow (Near atom)
open EndpointMotion (add)
open OrientedCut (neg)
open PrimitiveIncrement (difference)
open PrimitiveRate (formed)
open AdjacentSplice (Same)

private theorem double {j : Int} (J : 0<j) : 0<2*j :=
  Int.mul_pos (show (0:Int)<2 by decide) J

theorem fromCofinalNear {F G : Family} (CF : Cauchy F) (CG : Cauchy G)
    (W : ∀ j : Int, 0<j → ∀ n : Nat, ∃ x y, Late F n x ∧ Late G n y ∧ Near j x y) :
    Agree F G := by
  have P : ∀ j : Int, 0<j → MetricChart.Close j F G := by
    intro j J
    have J2 := double J
    have J4 := double J2
    obtain ⟨a,A⟩ := NamedContinuity.close_of_agree (show Agree F F from ⟨CF,CF⟩) J2
    obtain ⟨b,B⟩ := NamedContinuity.close_of_agree (show Agree G G from ⟨CG,CG⟩) J4
    obtain ⟨u,v,U,V,E⟩ := W (2*(2*j)) J4 (max a b)
    refine ⟨max a b,fun x y X Y => ?_⟩
    exact TubeAtlas.near_join
      (A x u (lower_cutoff (Nat.le_max_left ..) X) (lower_cutoff (Nat.le_max_left ..) U))
      (TubeAtlas.near_join E (B v y (lower_cutoff (Nat.le_max_right ..) V) (lower_cutoff (Nat.le_max_right ..) Y)))
  constructor <;> intro j J <;> obtain ⟨n,N⟩ := P j J
  · exact ⟨n,fun x y X Y => (N x y X Y).2⟩
  · exact ⟨n,fun y x Y X => (N x y X Y).1⟩

/-- With separated endpoints, a formed secant depends only on the
    semantic difference of numerator names, even if those names were
    produced by unrelated anchors or sampling paths. -/
theorem congr {X Y F G U V : Family} (RX : Ready X) (RY : Ready Y)
    (RF : Ready F) (RG : Ready G) (RU : Ready U) (RV : Ready V)
    (XY : AnchoredMean.Up X Y) (E : Agree (difference G F) (difference V U)) :
    Agree (formed X F Y G) (formed X U Y V) := by
  have CF := PrimitiveCut.cauchy RF.1 RG.1 RX.2 RY.2 RF.2 RG.2 XY
  have CU := PrimitiveCut.cauchy RU.1 RV.1 RX.2 RY.2 RU.2 RV.2 XY
  apply fromCofinalNear CF CU
  intro j J n
  obtain ⟨k,K,s,S⟩ := XY
  obtain ⟨t,T⟩ := NamedContinuity.close_of_agree E (Int.mul_pos K J)
  let d := max n (max s t)
  have DN := Nat.le_max_left n (max s t)
  have DS := Nat.le_trans (Nat.le_max_left s t) (Nat.le_max_right n (max s t))
  have DT := Nat.le_trans (Nat.le_max_right s t) (Nat.le_max_right n (max s t))
  obtain ⟨x,X⟩ := RX.1 d
  obtain ⟨y,Y⟩ := RY.1 d
  obtain ⟨p,P⟩ := PrimitiveIncrement.supply RG.1 RF.1 d
  obtain ⟨q,Q⟩ := PrimitiveIncrement.supply RV.1 RU.1 d
  have S0 := S x y (lower_cutoff DS X) (lower_cutoff DS Y)
  have XY0 := RelationalTail.pos K S0
  have D := T p q (lower_cutoff DT P) (lower_cutoff DT Q)
  obtain ⟨g,f,G,F,rfl⟩ := PrimitiveIncrement.late.mp P
  obtain ⟨v,u,V,U,rfl⟩ := PrimitiveIncrement.late.mp Q
  let z := RawRatio.rising x y (add g (neg f)) XY0
  let w := RawRatio.rising x y (add v (neg u)) XY0
  have Z : Same (WindowSlope.area x y z) (add g (neg f)) := (RawRatio.rising_iff XY0).mp rfl
  have W : Same (WindowSlope.area x y w) (add v (neg u)) := (RawRatio.rising_iff XY0).mp rfl
  exact ⟨z,w,PrimitiveRate.late.mpr ⟨x,f,y,g,lower_cutoff DN X,lower_cutoff DN F,
      lower_cutoff DN Y,lower_cutoff DN G,XY0,Z⟩,
    PrimitiveRate.late.mpr ⟨x,u,y,v,lower_cutoff DN X,lower_cutoff DN U,
      lower_cutoff DN Y,lower_cutoff DN V,XY0,W⟩,
    ⟨fun P => D.1 (GaugeReplay.carrySep Z W (WidthCancel.propagate S0 P)),
      fun P => D.2 (GaugeReplay.carrySep W Z (WidthCancel.propagate S0 P))⟩⟩

theorem zeroReady : Ready (constant (atom 0)) := by
  refine ⟨fun n => ⟨atom 0,n,Nat.le_refl _,rfl⟩,fun j J => ⟨0,?_⟩⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ P
  exact Int.lt_irrefl _ (RelationalTail.pos J P)

theorem subZero {F : Family} (R : Ready F) :
    Agree (difference F (constant (atom 0))) F := by
  apply CofinalSameAgreement0215.agree (PrimitiveIncrement.below R.2 zeroReady.2) R.2
  intro n
  obtain ⟨f,F⟩ := R.1 n
  refine ⟨_,f,PrimitiveIncrement.late.mpr ⟨f,atom 0,F,⟨n,Nat.le_refl _,rfl⟩,rfl⟩,F,?_⟩
  have Z : neg (atom 0) = atom 0 := OrientedCut.involution (atom 0) ▸ rfl
  rw [Z,Spike.Stack.symV f (atom 0),Spike.Stack.ze]
  rfl

#print axioms fromCofinalNear
#print axioms congr
#print axioms subZero
end CoefficientPole.AnchoredRateCongruence0410
