import QuadraticQuotientMesh0305
import QuadraticChangeWindow0305
import UniformNonlinearPush0305
import NonlinearJointCompletion0305
import CompletedQuotientLocal0250
import ControlledMapOrder0305
set_option autoImplicit false
namespace CoefficientPole.QuadraticAscendingRate0315
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open WindowSlope (area le)
open WindowOscillation (InWindow)
open MovingWindow (Near)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open SignedOrderCore (positive mulPos oneRep)
open QuadraticChange0305 (change secant jacobian)
open ValueJetMeshComparison0245 (actualGraph actualValue)
open DerivativeSeriesChart0155 (Chart)
open FiniteIntervalBounds (Bounded bounded_add bounded_mul)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedContinuity (Center)
open NamedGraph (Agree)
open GaugeReplay (carryLe)
local notation "M" => RealLinear.mul

open QuadraticQuotientMesh0305 (pulled control)

theorem imageWindow (r s c : Value) {a b : Value} (O : le a b)
    (S : MonotoneMeshImage0305.Monotone (change r s c) a b) :
    ∀ x, InWindow x a b → InWindow (change r s c x) (change r s c a) (change r s c b) :=
  fun x X => ⟨S a x ⟨SignedOrderCore.refl _,O⟩ X X.1,
    S x b X ⟨O,SignedOrderCore.refl _⟩ X.2⟩

theorem push (p q : Row) (l k : Nat) (r s c : Value) {a b : Value} {X : Family} {h P N : Int}
    (O : le a b) (S : MonotoneMeshImage0305.Monotone (change r s c) a b)
    (C : Chart p q l k (change r s c a) (change r s c b) X h P N) :
    NonlinearJointCompletion0305.BlockPush (change r s c) a b (change r s c a) (change r s c b)
      (pulled p q l k r s c) (actualGraph p q l k) := by
  intro j J n
  obtain ⟨A,AP,AB⟩ := (CompletedQuotientLocal0250.control p q l k C).bound
  have W := imageWindow r s c O S
  have N0 : 0 < Int.ofNat n+1 := Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide)
  have D (x : Value) (X' : InWindow x a b) : ∀ t z, InWindow t a b →
      actualGraph p q l k (change r s c x) (change r s c t) z → Bounded A z :=
    fun t z T E => let B := AB _ _ (W x X') (W t T)
      ⟨carryLe rfl E B.1,carryLe E rfl B.2⟩
  obtain ⟨i,I,K⟩ := UniformNonlinearPush0305.quadratic r s c a b
    (fun x => actualGraph p q l k (change r s c x)) AP (fun x t z X T G => D x X t z T G) S N0 J
  obtain ⟨k0,K0⟩ := oneRep I
  change i=Int.ofNat k0+1 at K0
  exact ⟨k0,fun x u v w X' U V H =>
    K _ (K0.symm ▸ Int.le_refl i) x u v w X' U V H⟩

theorem underRate (p q : Row) (l k : Nat) (r s c : Value) {a b : Value}
    {X U V Z : Family} {h P N : Int}
    (O : le a b) (S : MonotoneMeshImage0305.Monotone (change r s c) a b)
    (R : ControlledMapOrder0305.Rate (change r s c) a b) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (change r s c a) (change r s c b) Z h P N)
    (E : ∃ w, Upper U w ∧ Lower V w) :
    let f := change r s c
    let F := ParametricMesh0230.jointRead (pulled p q l k r s c) a b X U V
    let target := OrderFreeValueIntegral0255.integral p q l k (f a) (f b)
      (NamedQuotient.name a b f X) (NamedQuotient.name a b f U) (NamedQuotient.name a b f V)
    Supply F ∧ Cauchy F ∧ Agree F target := by
  let f := change r s c
  have B := imageWindow r s c O S
  have A := (B a ⟨SignedOrderCore.refl _,O⟩).2
  have H := control r s c a b
  have X' := CompletedControlledMap0305.mapCenter O H HX B
  have U' := CompletedControlledMap0305.mapCenter O H HU B
  have V' := CompletedControlledMap0305.mapCenter O H HV B
  have C' : Chart p q l k (f a) (f b) (NamedQuotient.name a b f X) h P N := ⟨X',C.2⟩
  have D := ControlledMapOrder0305.forward O H HU HV E R
  have M0 : ∀ Y, Center a b Y →
      NonlinearJointCompletion0305.ApproxMap f a b Y (NamedQuotient.name a b f Y) := by
    intro Y HY n
    have N1 : 0 < Int.ofNat n+1 := Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide)
    obtain ⟨i,I,Q⟩ := CompletedControlledMap0305.mapSample H HY.1 N1
    obtain ⟨k,K⟩ := oneRep I
    change i=Int.ofNat k+1 at K
    exact ⟨k,fun x X' N => Q x X' (K.symm ▸ N)⟩
  have strict : ∀ x y, InWindow x a b → InWindow y a b →
      CutAudit.lt x y → CutAudit.lt (f x) (f y) := by
    intro x y X' Y' L
    have V : RelationalTail.Sep (x.d*y.d) x y := by
      have E : 1≤y.v*x.d-x.v*y.d := by unfold CutAudit.lt at L; omega
      unfold RelationalTail.Sep
      simpa using Int.mul_le_mul_of_nonneg_left E (Int.le_of_lt (mulPos x.pos y.pos))
    obtain ⟨j,J,Q⟩ := R (x.d*y.d) (mulPos x.pos y.pos)
    exact RelationalTail.pos J (Q x y X' Y' V)
  exact NonlinearJointCompletion0305.quotient p q l k O A HX HU HV C' U' V' E D B
    strict (M0 X HX) (M0 U HU) (M0 V HV)
    (fun x t _ _ TL TR TT TH => ⟨t,_,TL,TR,TT,TH,actualValue p q l k (f x) (f t),rfl,rfl⟩)
    (push p q l k r s c O S C)

#print axioms underRate
end CoefficientPole.QuadraticAscendingRate0315
