import CompletedOffCenterSecant0215
set_option autoImplicit false
namespace CoefficientPole.RationalChartReadback0220
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Cauchy Late)
open NamedGraph (Agree constant)
open NamedContinuity (Center)
open WindowOscillation (InWindow)
open NamedBivariatePolynomial0030 (evaluate)
open DerivativeSeriesChart0155 (Chart)
open SignedOrderCore (positive)
open AdjacentSplice (Same)

private theorem equalConstant (x : Value) : Cauchy (constant x) := by
  intro j J
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩
  exact (CanonicalSecant.same_near J (show Same _ _ from rfl)).2

private theorem bivariate {F : Value → Value → Value} {a b c t : Value}
    (HC : InWindow c a b) (HT : InWindow t a b)
    (E : Cauchy (evaluate a b F (constant c) (constant t))) :
    Agree (evaluate a b F (constant c) (constant t)) (constant (F c t)) := by
  apply CofinalSameAgreement0215.agree E (equalConstant _)
  intro i
  refine ⟨_,_,⟨i,Nat.le_refl _,c,t,HC,HT,?_,?_,rfl⟩,⟨i,Nat.le_refl _,rfl⟩,rfl⟩
  · exact NamedContinuity.close_of_agree ⟨equalConstant c,equalConstant c⟩ (positive i)
  · exact NamedContinuity.close_of_agree ⟨equalConstant t,equalConstant t⟩ (positive i)

/-- The completed quotient and derivative recover the ordinary rational
    evaluation on rational points, in any exact rational representation. -/
theorem readback (p q : Row) (l k : Nat) {a b c t : Value} {s P N : Int}
    (O : WindowSlope.le a b) (C : Chart p q l k a b (constant c) s P N)
    (HC : InWindow c a b) (HT : InWindow t a b) :
    Agree (CompletedOffCenterSecant0215.value p q l k a b (constant c) (constant t))
      (constant (NamedBivariateGuard0030.quotient (NamedLeadingBivariate0010.suffix p l)
        (NamedLeadingBivariate0010.suffix q k) c t)) ∧
    Agree (CompletedActualDerivative0200.name p q l k a b (constant c) (constant t))
      (constant (CompletedActualDerivative0200.actual p q l k c t)) := by
  have HT0 := BernsteinLocalMargin2140.rationalCenter HT
  exact ⟨bivariate HC HT (CompletedOffCenterSecant0215.completeValue p q l k O C HT0).2,
    bivariate HC HT (ActualDerivativeLimit0210.certified p q l k O C HT0).2.1⟩

#print axioms readback
end CoefficientPole.RationalChartReadback0220
