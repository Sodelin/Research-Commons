import CanonicalSecant
import ControlledSecantSubstitution0325
set_option autoImplicit false
namespace CoefficientPole.ChartLocalSecant0330
open ModulusZone (Value)
open WindowOscillation (InWindow)
open WindowSlope (le area)
open AdjacentSplice (Same)
open EndpointMotion (add)
open OrientedCut (neg)
open FiniteQuotientModulus (Control)
open NonlinearTaggedPush0305 (Exact)

private instance inWindowDecidable (x a b : Value) : Decidable (InWindow x a b) :=
  inferInstanceAs (Decidable ((a.v*x.d≤x.v*a.d) ∧ (x.v*b.d≤b.v*x.d)))

def LocalExact (a b : Value) (f : Value → Value) (S : Value → Value → Value) : Prop :=
  ∀ x y, InWindow x a b → InWindow y a b → Same (area x y (S x y)) (add (f y) (neg (f x)))

/-- Totalize the secant *certificate*, not its analytic hypotheses.
    Off-chart values never participate in a chart mesh or modulus. -/
def extend (a b : Value) (f : Value → Value) (S : Value → Value → Value) (x y : Value) : Value :=
  if InWindow x a b ∧ InWindow y a b then S x y
  else CanonicalSecant.reading f (fun t => S t t) x y

theorem onChart {a b : Value} {f : Value → Value} {S : Value → Value → Value}
    {x y : Value} (X : InWindow x a b) (Y : InWindow y a b) :
    extend a b f S x y = S x y := by simp [extend,X,Y]

theorem diagonal (a b : Value) (f : Value → Value) (S : Value → Value → Value) (x : Value) :
    extend a b f S x x=S x x := by
  by_cases H : InWindow x a b
  · exact onChart H H
  · simp only [extend,H,and_self,if_false]
    exact CanonicalSecant.diagonal rfl

theorem exact {a b : Value} {f : Value → Value} {S : Value → Value → Value}
    (G : LocalExact a b f S) (R : ∀ {x y}, Same x y → Same (f x) (f y)) :
    Exact f (extend a b f S) := by
  intro x y
  by_cases H : InWindow x a b ∧ InWindow y a b
  · rw [onChart H.1 H.2]; exact G x y H.1 H.2
  · simpa only [extend,if_neg H,CanonicalSecant.change] using
      (CanonicalSecant.exact (F:=f) (D:=fun t => S t t) (x:=x) (y:=y) R)

theorem control {a b : Value} {f : Value → Value} {S : Value → Value → Value} (C : Control S a b) :
    Control (extend a b f S) a b := by
  obtain ⟨r,R,B⟩ := C.bound
  refine ⟨⟨r,R,fun x y X Y => ?_⟩,?_⟩
  · rw [onChart X Y]; exact B x y X Y
  · intro j J
    obtain ⟨k,K,T⟩ := C.near j J
    refine ⟨k,K,fun x y u v X Y U V P Q => ?_⟩
    rw [onChart X Y,onChart U V]; exact T x y u v X Y U V P Q

theorem pulledAlias (p q : MasonGeneralRationalABC.Row) (l k : Nat) (a b : Value)
    (f : Value → Value) (S : Value → Value → Value) :
    ControlledSecantMesh0325.pulled p q l k f (extend a b f S) =
      ControlledSecantMesh0325.pulled p q l k f S := by
  funext x
  unfold ControlledSecantMesh0325.pulled
  rw [show (fun t => extend a b f S t t) = (fun t => S t t) from funext (diagonal a b f S)]


open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy Upper Lower)
open NamedGraph (Agree)
open NamedContinuity (Center)
open ControlledMapOrder0305 (Rate ReverseRate)
open NamedQuotient (Controlled name)
open DerivativeSeriesChart0155 (Chart)
open OrderFreeValueIntegral0255 (integral)
open ControlledSecantMesh0325 (pulled)
theorem increasing (p q : Row) (l k : Nat) {f : Value → Value} {S : Value → Value → Value}
    {a b : Value} {X U V Z : Family} {h P N : Int}
    (O : le a b) (F : Controlled f a b) (C0 : Control S a b) (E0 : LocalExact a b f S)
    (E1 : ∀ {x y}, Same x y → Same (f x) (f y)) (R : Rate f a b)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (f a) (f b) Z h P N) (E : ∃ u, Upper U u ∧ Lower V u) :
    let G := ParametricMesh0230.jointRead (pulled p q l k f S) a b X U V
    Supply G ∧ Cauchy G ∧ Agree G
      (integral p q l k (f a) (f b) (name a b f X) (name a b f U) (name a b f V)) := by
  have T := ControlledSecantSubstitution0325.increasing p q l k O F (control C0) (exact E0 E1) E1 R HX HU HV C E
  rw [pulledAlias p q l k a b f S] at T
  exact T

theorem decreasing (p q : Row) (l k : Nat) {f : Value → Value} {S : Value → Value → Value}
    {a b : Value} {X U V Z : Family} {h P N : Int}
    (O : le a b) (F : Controlled f a b) (C0 : Control S a b) (E0 : LocalExact a b f S)
    (E1 : ∀ {x y}, Same x y → Same (f x) (f y)) (R : ReverseRate f a b)
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k (f b) (f a) Z h P N) (E : ∃ u, Upper U u ∧ Lower V u) :
    let G := ParametricMesh0230.jointRead (pulled p q l k f S) a b X U V
    Supply G ∧ Cauchy G ∧ Agree G
      (integral p q l k (f b) (f a) (name a b f X) (name a b f U) (name a b f V)) := by
  have T := ControlledSecantSubstitution0325.decreasing p q l k O F (control C0) (exact E0 E1) E1 R HX HU HV C E
  rw [pulledAlias p q l k a b f S] at T
  exact T

#print axioms increasing
#print axioms decreasing
#print axioms onChart
#print axioms diagonal
#print axioms exact
#print axioms control
#print axioms pulledAlias
end CoefficientPole.ChartLocalSecant0330
