import QuadraticDescendingMesh0315
import QuadraticQuotientMesh0305
import QuadraticReverseRate0305
import UniformDescendingPush0315
import ControlledDecreasingSubstitution0315
set_option autoImplicit false
namespace CoefficientPole.QuadraticDescendingIntegral0315
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedGraph (Agree)
open NamedContinuity (Center)
open WindowSlope (le)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open QuadraticChange0305 (change jacobian)
open QuadraticQuotientMesh0305 (pulled control)
open ValueJetMeshComparison0245 (actualGraph actualValue)
open FiniteIntervalBounds (Bounded)
open GaugeReplay (carryLe)
open SignedOrderCore (oneRep mulPos)
open NonlinearDescendingPush0315 (Antitone)

theorem imageWindow (r s c : Value) {a b : Value} (O : le a b)
    (S : Antitone (change r s c) a b) :
    ∀ x, InWindow x a b → InWindow (change r s c x) (change r s c b) (change r s c a) :=
  fun x X => ⟨S x b X ⟨O,SignedOrderCore.refl _⟩ X.2,
    S a x ⟨SignedOrderCore.refl _,O⟩ X X.1⟩

theorem push (p q : Row) (l k : Nat) (r s c : Value) {a b : Value} {X : Family} {h P N : Int}
    (O : le a b) (S : Antitone (change r s c) a b)
    (C : Chart p q l k (change r s c b) (change r s c a) X h P N) :
    DecreasingJointCompletion0315.BlockPush (change r s c) a b (change r s c b) (change r s c a)
      (pulled p q l k r s c) (actualGraph p q l k) := by
  intro j J n
  obtain ⟨A,AP,AB⟩ := (CompletedQuotientLocal0250.control p q l k C).bound
  have W := imageWindow r s c O S
  have N0 : 0 < Int.ofNat n+1 := Int.add_pos_of_nonneg_of_pos (Int.ofNat_zero_le _) (by decide)
  have D (x t z : Value) (X' : InWindow x a b) (T : InWindow t a b)
      (E : actualGraph p q l k (change r s c x) (change r s c t) z) : Bounded A z :=
    let B := AB _ _ (W x X') (W t T)
    ⟨carryLe rfl E B.1,carryLe E rfl B.2⟩
  obtain ⟨i,I,K⟩ := UniformDescendingPush0315.quadratic r s c a b
    (fun x => actualGraph p q l k (change r s c x)) AP D S N0 J
  obtain ⟨k0,K0⟩ := oneRep I
  change i=Int.ofNat k0+1 at K0
  exact ⟨k0,fun x u v w X' U V H => K _ (K0.symm ▸ Int.le_refl i) x u v w X' U V H⟩

/-- Quantitative separation (not a nonzero derivative everywhere) is
    the premise needed to compare completed endpoint order. -/
theorem underRate (p q : Row) (l k : Nat) (r s c : Value) {a b : Value}
    {X U V Z : Family} {h P N : Int}
    (O : le a b) (S : Antitone (change r s c) a b)
    (R : ControlledMapOrder0305.ReverseRate (change r s c) a b)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (change r s c b) (change r s c a) Z h P N)
    (E : ∃ w, Upper U w ∧ Lower V w) :
    let f := change r s c
    let G := ParametricMesh0230.jointRead (pulled p q l k r s c) a b X U V
    let target := OrderFreeValueIntegral0255.integral p q l k (f b) (f a)
      (NamedQuotient.name a b f X) (NamedQuotient.name a b f U) (NamedQuotient.name a b f V)
    Supply G ∧ Cauchy G ∧ Agree G target := by
  let f := change r s c
  have B := imageWindow r s c O S
  have A := (B a ⟨SignedOrderCore.refl _,O⟩).1
  have F := control r s c a b
  have X' := CompletedControlledMap0305.mapCenter O F HX B
  have C' : Chart p q l k (f b) (f a) (NamedQuotient.name a b f X) h P N := ⟨X',C.2⟩
  exact ControlledDecreasingSubstitution0315.quotient p q l k O A HX HU HV C' E B F R
    (fun x t _ _ TL TR TT TH => ⟨t,_,TL,TR,TT,TH,actualValue p q l k (f x) (f t),rfl,rfl⟩)
    (push p q l k r s c O S C)

theorem completed (p q : Row) (l k : Nat) (r s c : Value) {a b : Value}
    {X U V Z : Family} {h P N : Int}
    (O : le a b) (S : QuadraticDescendingMesh0315.NegativeGuard s c a b)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (change r s c b) (change r s c a) Z h P N)
    (E : ∃ w, Upper U w ∧ Lower V w) :
    let f := change r s c
    let G := ParametricMesh0230.jointRead (pulled p q l k r s c) a b X U V
    let target := OrderFreeValueIntegral0255.integral p q l k (f b) (f a)
      (NamedQuotient.name a b f X) (NamedQuotient.name a b f U) (NamedQuotient.name a b f V)
    Supply G ∧ Cauchy G ∧ Agree G target := by
  obtain ⟨n,N0,D⟩ := QuadraticReverseRate0305.endpoint r s c S
  exact underRate p q l k r s c O (QuadraticDescendingMesh0315.antitone r s c S)
    (fun j J => ⟨j*n,mulPos J N0,D j⟩) HX HU HV C E

#print axioms push
#print axioms underRate
#print axioms completed
end CoefficientPole.QuadraticDescendingIntegral0315
