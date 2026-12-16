import ControlledSecantMesh0325
import ControlledBranchSubstitution0325
import PolynomialSecantRate0325
set_option autoImplicit false
namespace CoefficientPole.ControlledSecantSubstitution0325
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Lower Upper)
open NamedContinuity (Center)
open NamedGraph (Agree)
open WindowSlope (le)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open NonlinearTaggedPush0305 (Exact)
open NamedQuotient (Controlled name)
open FiniteQuotientModulus (Control)
open ValueJetMeshComparison0245 (actualValue)
open ControlledSecantMesh0325 (pulled)
open ControlledMapOrder0305 (Rate ReverseRate)
open AdjacentSplice (Same)
open OrderFreeValueIntegral0255 (integral)

private theorem dense (p q : Row) (l k : Nat) {f : Value → Value} {S : Value → Value → Value} {a b : Value} :
    ∀ x, RationalDensity.Dense (pulled p q l k f S x) a b :=
  fun x t _ _ A B C D => ⟨t,_,A,B,C,D,actualValue p q l k (f x) (f t),rfl,rfl⟩

/-- General secant transfer: the map need not be polynomial. The
    stand-in for the Jacobian is the diagonal of a controlled exact
    divided-difference certificate, so continuity in two slots gives
    the needed tag error without a separate differentiability premise. -/
theorem increasing (p q : Row) (l k : Nat) {f : Value → Value} {S : Value → Value → Value}
    {a b : Value} {X U V Z : Family} {h P N : Int}
    (O : le a b) (F : Controlled f a b) (D : Control S a b) (E0 : Exact f S)
    (E1 : ∀ {x y}, Same x y → Same (f x) (f y)) (R : Rate f a b)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (f a) (f b) Z h P N) (E : ∃ u, Upper U u ∧ Lower V u) :
    let G := ParametricMesh0230.jointRead (pulled p q l k f S) a b X U V
    Supply G ∧ Cauchy G ∧ Agree G
      (integral p q l k (f a) (f b) (name a b f X) (name a b f U) (name a b f V)) := by
  have M := PolynomialSecantRate0325.monotone R E1
  have B : ∀ x, InWindow x a b → InWindow (f x) (f a) (f b) :=
    fun x X0 => ⟨M a x ⟨SignedOrderCore.refl _,O⟩ X0 X0.1,
      M x b X0 ⟨O,SignedOrderCore.refl _⟩ X0.2⟩
  have X' := CompletedControlledMap0305.mapCenter O F HX B
  exact ControlledBranchSubstitution0325.increasing p q l k O (B a ⟨SignedOrderCore.refl _,O⟩).2
    HX HU HV ⟨X',C.2⟩ B F E R (dense p q l k)
    (ControlledSecantMesh0325.forward p q l k C B M E0 F D)

theorem decreasing (p q : Row) (l k : Nat) {f : Value → Value} {S : Value → Value → Value}
    {a b : Value} {X U V Z : Family} {h P N : Int}
    (O : le a b) (F : Controlled f a b) (D : Control S a b) (E0 : Exact f S)
    (E1 : ∀ {x y}, Same x y → Same (f x) (f y)) (R : ReverseRate f a b)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (f b) (f a) Z h P N) (E : ∃ u, Upper U u ∧ Lower V u) :
    let G := ParametricMesh0230.jointRead (pulled p q l k f S) a b X U V
    Supply G ∧ Cauchy G ∧ Agree G
      (integral p q l k (f b) (f a) (name a b f X) (name a b f U) (name a b f V)) := by
  have M := PolynomialSecantRate0325.antitone R E1
  have B : ∀ x, InWindow x a b → InWindow (f x) (f b) (f a) :=
    fun x X0 => ⟨M x b X0 ⟨O,SignedOrderCore.refl _⟩ X0.2,
      M a x ⟨SignedOrderCore.refl _,O⟩ X0 X0.1⟩
  have X' := CompletedControlledMap0305.mapCenter O F HX B
  exact ControlledDecreasingSubstitution0315.quotient p q l k O (B a ⟨SignedOrderCore.refl _,O⟩).1
    HX HU HV ⟨X',C.2⟩ E B F R (dense p q l k)
    (ControlledSecantMesh0325.backward p q l k C B M E0 F D)

#print axioms increasing
#print axioms decreasing
end CoefficientPole.ControlledSecantSubstitution0325
