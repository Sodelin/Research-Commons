import CompletedAffineEvaluate0255
set_option autoImplicit false
namespace CoefficientPole.AffineQuotientValues0255
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open NamedGraph (Agree)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open WindowSlope (le)
open DerivativeSeriesChart0155 (Chart)
open ValueJetMeshComparison0245 (actualValue)
open CompletedOffCenterSecant0215 (value)
open PrimitiveIncrement (difference)
open NamedBivariatePolynomial0030 (evaluate)
open PolynomialAffineCompiler (affine)
open RepresentedAffinePoint (graph)

def pulled (p q : Row) (l k : Nat) (r s : Value) (x y : Value) : Value :=
  actualValue p q l k (affine r s x) (affine r s y)

theorem one (p q : Row) (l k : Nat) (r s : Value) {a b c d : Value} {X Y Z : Family} {h P N : Int}
    (O : le a b) (U : le c d) (HX : Center a b X) (HY : Center a b Y)
    (H : Chart p q l k c d Z h P N)
    (B : ∀ x, InWindow x a b → InWindow (affine r s x) c d) :
    Agree (evaluate a b (pulled p q l k r s) X Y)
      (value p q l k c d (graph r s X) (graph r s Y)) :=
  CompletedAffineEvaluate0255.agrees r s O U HX HY (CompletedQuotientLocal0250.control p q l k H) B

theorem increment (p q : Row) (l k : Nat) (r s : Value) {a b c d : Value} {X U V Z : Family} {h P N : Int}
    (O : le a b) (A : le c d) (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (H : Chart p q l k c d Z h P N)
    (B : ∀ x, InWindow x a b → InWindow (affine r s x) c d) :
    Agree (difference (evaluate a b (pulled p q l k r s) X V)
        (evaluate a b (pulled p q l k r s) X U))
      (difference (value p q l k c d (graph r s X) (graph r s V))
        (value p q l k c d (graph r s X) (graph r s U))) :=
  PrimitiveIncrement.congr (one p q l k r s O A HX HV H B) (one p q l k r s O A HX HU H B)

theorem positive (p q : Row) (l k : Nat) (r s : Value) {a b : Value} {X U V Z : Family} {h P N : Int}
    (O : le a b) (A : le (affine r s a) (affine r s b))
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (H : Chart p q l k (affine r s a) (affine r s b) Z h P N) (S : 0<s.v) :
    Agree (difference (evaluate a b (pulled p q l k r s) X V)
        (evaluate a b (pulled p q l k r s) X U))
      (difference (value p q l k (affine r s a) (affine r s b) (graph r s X) (graph r s V))
        (value p q l k (affine r s a) (affine r s b) (graph r s X) (graph r s U))) :=
  increment p q l k r s O A HX HU HV H (fun _ W => RepresentedAffinePoint.bounds_pos S W.1 W.2)

theorem negative (p q : Row) (l k : Nat) (r s : Value) {a b : Value} {X U V Z : Family} {h P N : Int}
    (O : le a b) (A : le (affine r s b) (affine r s a))
    (HX : Center a b X) (HU : Center a b U) (HV : Center a b V)
    (H : Chart p q l k (affine r s b) (affine r s a) Z h P N) (S : s.v<0) :
    Agree (difference (evaluate a b (pulled p q l k r s) X V)
        (evaluate a b (pulled p q l k r s) X U))
      (difference (value p q l k (affine r s b) (affine r s a) (graph r s X) (graph r s V))
        (value p q l k (affine r s b) (affine r s a) (graph r s X) (graph r s U))) :=
  increment p q l k r s O A HX HU HV H (fun _ W => RepresentedAffinePoint.bounds_neg S W.1 W.2)

#print axioms one
#print axioms increment
#print axioms positive
#print axioms negative
end CoefficientPole.AffineQuotientValues0255
