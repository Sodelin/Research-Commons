import AffineQuotientGraph0300
set_option autoImplicit false
namespace CoefficientPole.GuardedAffineQuotient0300
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open PolynomialAffineCompiler (affine)
open RelationalTail (Family Supply Cauchy Sep)
open FiniteQuotientModulus (Control)
open WindowOscillation (InWindow)
open WindowSlope (le)
open NamedContinuity (Center)
open NamedBivariatePolynomial0030 (evaluate)
open DerivativeSeriesChart0155 (Chart)
open AffineQuotientValues0255 (pulled)
open AffineQuotientGraph0300 (jacobian suffixSame)
open NamedLeadingBivariate0010 (suffix)
open RationalProgram (Away)
open SignedOrderCore (positive mulPos)

private theorem scalar (s : Value) {a b : Value} :
    Control (fun _ _ => s) a b := by
  have H := FiniteScalarModulus.major_bounds s
  refine ⟨⟨_,H.1,fun _ _ _ _ => H.2⟩,?_⟩
  intro j J
  have A : ¬Sep j s s := fun E =>
    SignedOrderCore.noLt (SignedOrderCore.refl _) (RelationalTail.pos J E)
  exact ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ => ⟨A,A⟩⟩

theorem controlled (p q : Row) (l k : Nat) (r s : Value) {a b c d : Value}
    {X : Family} {h P N : Int} (C : Chart p q l k c d X h P N)
    (B : ∀ x, InWindow x a b → InWindow (affine r s x) c d) :
    Control (jacobian p q l k r s) a b :=
  (CompletedAffineEvaluate0255.pullControl r s (CompletedQuotientLocal0250.control p q l k C) B).product
    (scalar s)

theorem completed (p q : Row) (l k : Nat) (r s : Value) {a b c d : Value}
    {X U V : Family} {h P N : Int} (O : le a b) (HU : Center a b U) (HV : Center a b V)
    (C : Chart p q l k c d X h P N)
    (B : ∀ x, InWindow x a b → InWindow (affine r s x) c d) :
    Supply (evaluate a b (jacobian p q l k r s) U V) ∧
      Cauchy (evaluate a b (jacobian p q l k r s) U V) :=
  NamedBivariatePolynomial0030.completion (controlled p q l k r s C B) O HU HV

/-- Composing changes of coordinates retains the original positive
    denominator margin on the composite chart. -/
theorem composedGuard (p q : Row) (l k : Nat) (r s u v : Value) {a b c d e f : Value}
    {X : Family} {h P N : Int} (C : Chart p q l k e f X h P N)
    (A : ∀ x, InWindow x a b → InWindow (affine u v x) c d)
    (B : ∀ x, InWindow x c d → InWindow (affine r s x) e f)
    {x y : Value} (HX : InWindow x a b) (HY : InWindow y a b) :
    Away (2*(2*h)) (suffix q k (affine (affine r s u) (RealLinear.mul v s) x)
      (affine (affine r s u) (RealLinear.mul v s) y)) := by
  have H := mulPos (positive 1) (mulPos (positive 1) C.2.1)
  have R := AffineQuotientGraph0300.guard p q l k r s C B (A x HX) (A y HY)
  have E := suffixSame q k (RepresentedAffineComposition.rational_comp r s u v x)
    (RepresentedAffineComposition.rational_comp r s u v y)
  exact SquarefreeGuardTransfer.same_away H E R

#print axioms controlled
#print axioms completed
#print axioms composedGuard
end CoefficientPole.GuardedAffineQuotient0300
