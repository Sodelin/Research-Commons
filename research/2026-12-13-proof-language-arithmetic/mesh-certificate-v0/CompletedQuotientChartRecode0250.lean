import CompletedQuotientLocal0250
set_option autoImplicit false
namespace CoefficientPole.CompletedQuotientChartRecode0250
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy)
open NamedGraph (Agree)
open NamedContinuity (Center approximate)
open WindowOscillation (InWindow)
open WindowSlope (le)
open SignedOrderCore (positive)
open DerivativeSeriesChart0155 (Chart)
open NamedBivariatePolynomial0030 (evaluate)
open CompletedOffCenterSecant0215 (value)

theorem read {a b c d : Value} {F : Value → Value → Value} {X Y : Family}
    (A : le a c) (B : le d b) {i : Nat} {w : Value}
    (R : Late (evaluate c d F X Y) i w) : Late (evaluate a b F X Y) i w := by
  obtain ⟨j,J,x,y,WX,WY,CX,CY,E⟩ := R
  have inside {t : Value} (T : InWindow t c d) : InWindow t a b :=
    ⟨Spike.Stack.transV A T.1,Spike.Stack.transV T.2 B⟩
  exact ⟨j,J,x,y,inside WX,inside WY,CX,CY,E⟩

/-- Narrowing the ambient interval does not change the completed evaluation
    if both inputs remain centered there. No modulus on the smaller interval
    is required separately. -/
theorem restrict {a b c d : Value} {F : Value → Value → Value} {X Y : Family}
    (A : le a c) (B : le d b) (O : le c d) (HX : Center c d X) (HY : Center c d Y)
    (Q : Cauchy (evaluate a b F X Y)) :
    Supply (evaluate c d F X Y) ∧ Cauchy (evaluate c d F X Y) ∧
      Agree (evaluate c d F X Y) (evaluate a b F X Y) := by
  have S := NamedBivariatePolynomial0030.supply (F:=F) O HX HY
  refine ⟨S,?_,?_,?_⟩ <;> intro j J <;> obtain ⟨i,I⟩ := Q j J <;> refine ⟨i,?_⟩
  · exact fun x y X Y => I x y (read A B X) (read A B Y)
  · exact fun x y X Y => I x y (read A B X) Y
  · exact fun x y X Y => I x y X (read A B Y)

theorem actual (p q : Row) (l k : Nat) {a b c d : Value} {X Y : Family} {s P N : Int}
    (A : le a c) (B : le d b) (O : le a b) (F : le c d)
    (C : Chart p q l k a b X s P N) (Y0 : Center a b Y)
    (HX : Center c d X) (HY : Center c d Y) :
    Supply (value p q l k c d X Y) ∧ Cauchy (value p q l k c d X Y) ∧
      Agree (value p q l k c d X Y) (value p q l k a b X Y) :=
  restrict A B F HX HY (CompletedOffCenterSecant0215.completeValue p q l k O C Y0).2

#print axioms read
#print axioms restrict
#print axioms actual
end CoefficientPole.CompletedQuotientChartRecode0250
