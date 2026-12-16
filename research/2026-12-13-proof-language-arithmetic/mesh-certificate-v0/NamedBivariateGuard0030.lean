import NamedBivariatePolynomial0030
set_option autoImplicit false
namespace CoefficientPole.NamedBivariateGuard0030
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Late lower_cutoff)
open NamedContinuity (Center)
open FiniteQuotientModulus (Control)
open RationalProgram (Away inv inv_box inv_near)
open NamedBivariatePolynomial0030 (evaluate)
open SignedOrderCore (positive mulPos)
local notation "M" => RealLinear.mul
variable {a b : Value} {X Y : Family} {F G : Value → Value → Value}

def quotient (F G : Value → Value → Value) (x y : Value) : Value :=
  M (F x y) (inv (G x y))

/-- A guard only on sufficiently late paired readings suffices; no
    reciprocal assumption over the whole rational window is imposed. -/
theorem completion (O : WindowSlope.le a b)
    (HX : Center a b X) (HY : Center a b Y) (CF : Control F a b) (CG : Control G a b)
    {n : Int} (N : 0<n)
    (guard : ∃ i : Nat, ∀ d, Late (evaluate a b G X Y) i d → Away n d) :
    Supply (evaluate a b (quotient F G) X Y) ∧ Cauchy (evaluate a b (quotient F G) X Y) := by
  refine ⟨NamedBivariatePolynomial0030.supply O HX HY,?_⟩
  obtain ⟨M₀,P,FB⟩ := CF.bound
  have CA := (NamedBivariatePolynomial0030.completion CF O HX HY).2
  have CB := (NamedBivariatePolynomial0030.completion CG O HX HY).2
  obtain ⟨i,H⟩ := guard
  intro j J
  have D := mulPos (positive 1) J
  obtain ⟨l,A⟩ := CA ((2*j)*n) (mulPos D N)
  obtain ⟨r,B⟩ := CB (((2*j)*M₀)*(n*n)) (mulPos (mulPos D P) (mulPos N N))
  let t := i+l+r
  refine ⟨t,?_⟩
  rintro _ _ ⟨h,T,x,y,WX,WY,CX,CY,rfl⟩ ⟨s,U,u,v,WU,WV,CU,CV,rfl⟩
  have one (f : Value → Value → Value) : Late (evaluate a b f X Y) t (f x y) :=
    ⟨h,T,x,y,WX,WY,CX,CY,rfl⟩
  have two (f : Value → Value → Value) : Late (evaluate a b f X Y) t (f u v) :=
    ⟨s,U,u,v,WU,WV,CU,CV,rfl⟩
  have il : i ≤ t := Nat.le_trans (Nat.le_add_right i l) (Nat.le_add_right (i+l) r)
  have ll : l ≤ t := Nat.le_trans (Nat.le_add_left l i) (Nat.le_add_right (i+l) r)
  have rl : r ≤ t := Nat.le_add_left r (i+l)
  have W₁ := H _ (lower_cutoff il (one G))
  have W₂ := H _ (lower_cutoff il (two G))
  have A₁ := lower_cutoff ll (one F)
  have A₂ := lower_cutoff ll (two F)
  have B₁ := lower_cutoff rl (one G)
  have B₂ := lower_cutoff rl (two G)
  exact (FiniteProductModulus.bounded_product_near J (FB u v WU WV)
    (inv_box N W₁) ⟨A _ _ A₂ A₁,A _ _ A₁ A₂⟩
    (inv_near N W₁ W₂ ⟨B _ _ B₂ B₁,B _ _ B₁ B₂⟩)).2

#print axioms completion
end CoefficientPole.NamedBivariateGuard0030
