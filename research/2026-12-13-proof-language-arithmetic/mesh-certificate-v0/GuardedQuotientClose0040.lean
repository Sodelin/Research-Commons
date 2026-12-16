import NamedBivariateQuotientCongr0035
set_option autoImplicit false
namespace CoefficientPole.GuardedQuotientClose0040
open ModulusZone (Value)
open RelationalTail (Family Late lower_cutoff)
open MetricChart (Close)
open FiniteQuotientModulus (Control)
open RationalProgram (inv_box inv_near)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open NamedBivariateQuotientCongr0035 (TailAway)
open SignedOrderCore PairArithmetic
variable {a b : Value} {X X' Y Y' : Family} {F G : Value → Value → Value}

 /-- Quantified finite precision rather than exact input equivalence.
     The denominator certificates are only required on the two late tails. -/
theorem compare {L n j : Int} (FB : ∀ x y, WindowOscillation.InWindow x a b → WindowOscillation.InWindow y a b → FiniteIntervalBounds.Bounded L (F x y)) (N : 0<n) (J : 0<j)
    (P : TailAway G a b X Y n) (Q : TailAway G a b X' Y' n) :
      (Close ((2*j)*n) (evaluate a b F X Y) (evaluate a b F X' Y') →
       Close (((2*j)*L)*(n*n)) (evaluate a b G X Y) (evaluate a b G X' Y') →
       Close j (evaluate a b (quotient F G) X Y) (evaluate a b (quotient F G) X' Y')) := by
  intro A B
  obtain ⟨i,T⟩ := P
  obtain ⟨i',T'⟩ := Q
  obtain ⟨l,H⟩ := A
  obtain ⟨r,K⟩ := B
  let t := i+i'+l+r
  refine ⟨t,?_⟩
  rintro _ _ ⟨h,S,x,y,WX,WY,CX,CY,rfl⟩ ⟨s,U,u,v,WU,WV,CU,CV,rfl⟩
  have one (f : Value → Value → Value) : Late (evaluate a b f X Y) t (f x y) :=
    ⟨h,S,x,y,WX,WY,CX,CY,rfl⟩
  have two (f : Value → Value → Value) : Late (evaluate a b f X' Y') t (f u v) :=
    ⟨s,U,u,v,WU,WV,CU,CV,rfl⟩
  have il : i≤t := by dsimp [t]; omega
  have jr : i'≤t := by dsimp [t]; omega
  have ll : l≤t := by dsimp [t]; omega
  have rr : r≤t := by dsimp [t]; omega
  have W₁ := T _ (lower_cutoff il (one G))
  have W₂ := T' _ (lower_cutoff jr (two G))
  exact FiniteProductModulus.bounded_product_near J (FB u v WU WV)
    (inv_box N W₁) (H _ _ (lower_cutoff ll (one F)) (lower_cutoff ll (two F)))
    (inv_near N W₁ W₂ (K _ _ (lower_cutoff rr (one G)) (lower_cutoff rr (two G))))

#print axioms compare
end CoefficientPole.GuardedQuotientClose0040
