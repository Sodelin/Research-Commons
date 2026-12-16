import RationalCoordinateSubstitution0330
import CompletedRationalCoordinate0330
import OrderFreeFoldSeams0315
set_option autoImplicit false
namespace CoefficientPole.RationalIntegralCoordinateRecode0330
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open NamedContinuity (Center)
open NamedGraph (Agree)
open WindowSlope (le)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open OrderFreeValueIntegral0255 (integral)
open HornerQuotientSecant0200 (value)
open CompletedPolynomialCoordinate0325 (polynomial)
open CompletedRationalCoordinate0330 (quotient)
open NamedQuotient (name)

abbrev independent (A B : List Value) (X : Family) : Family :=
  quotient (polynomial A X) (polynomial B X)

theorem center (A B : List Value) {a b c d : Value} {X : Family} (O : le a b)
    (D : RationalCoordinate0330.Guard B a b) (HX : Center a b X)
    (G : ∀ x, InWindow x a b → InWindow (value A B x) c d) :
    Center c d (independent A B X) ∧ Agree (name a b (value A B) X) (independent A B X) := by
  have T := CompletedControlledMap0305.mapCenter O (RationalCoordinate0330.valueControl A B D) HX G
  obtain ⟨S,C,E⟩ := CompletedRationalCoordinate0330.exact A B O HX D
  exact ⟨⟨S,C,fun x L => ((FixedSorted.both T.1 S E x).1).mp (T.2.2.1 x L),
    fun x R => ((FixedSorted.both T.1 S E x).2).mp (T.2.2.2 x R)⟩,E⟩

/-- Center and both endpoints may be evaluated by independent completed
    Horner products and a completed division. The integral is unaltered
    with no ordering hypothesis on either pair of endpoint names. -/
theorem imageIntegral (p q : Row) (l k : Nat) (A B : List Value) {a b c d : Value}
    {X U V : Family} {h P N : Int} (O : le a b) (O' : le c d)
    (D : RationalCoordinate0330.Guard B a b) (HX : Center a b X)
    (HU : Center a b U) (HV : Center a b V)
    (G : ∀ x, InWindow x a b → InWindow (value A B x) c d)
    (C : Chart p q l k c d (name a b (value A B) X) h P N) :
    Agree (integral p q l k c d (name a b (value A B) X)
      (name a b (value A B) U) (name a b (value A B) V))
      (integral p q l k c d (independent A B X) (independent A B U) (independent A B V)) := by
  have Control := RationalCoordinate0330.valueControl A B D
  obtain ⟨X',AX⟩ := center A B O D HX G
  obtain ⟨U',AU⟩ := center A B O D HU G
  obtain ⟨V',AV⟩ := center A B O D HV G
  have U0 := CompletedControlledMap0305.mapCenter O Control HU G
  have V0 := CompletedControlledMap0305.mapCenter O Control HV G
  exact OrderFreeFoldSeams0315.recode p q l k O' C ⟨X',C.2⟩ U0 U' V0 V' AX AU AV

#print axioms center
#print axioms imageIntegral
end CoefficientPole.RationalIntegralCoordinateRecode0330
