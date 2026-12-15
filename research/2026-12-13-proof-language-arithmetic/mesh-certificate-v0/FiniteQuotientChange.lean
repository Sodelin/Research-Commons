import FiniteSecantProduct
import FiniteInverseChange
set_option autoImplicit false
namespace FiniteQuotientChange
open ModulusZone (Value)
open WindowSlope (area)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open RationalProgram (Away inv)

theorem chain {x y v₀ v₁ s t : Value}
    (g : Same (area x y s) (add v₁ (neg v₀))) :
    Same (area x y (mul s t)) (area v₀ v₁ t) :=
  same_trans (FiniteSecantProduct.scale g t) (RealLinear.slope v₀ v₁ t).symm

def inverse_secant (s v₀ v₁ : Value) :=
  mul s (neg (mul (inv v₀) (inv v₁)))

theorem inverse {x y v₀ v₁ s : Value} {n : Int}
    (p : 0<n) (h : Away n v₀) (r : Away n v₁)
    (g : Same (area x y s) (add v₁ (neg v₀))) :
    Same (area x y (inverse_secant s v₀ v₁)) (add (inv v₁) (neg (inv v₀))) :=
  same_trans (chain g) (FiniteInverseChange.change p h r)

def quotient_secant (s t f₁ g₀ g₁ : Value) :=
  add (mul s (inv g₀)) (mul (inverse_secant t g₀ g₁) f₁)

theorem quotient {x y f₀ f₁ g₀ g₁ s t : Value} {n : Int}
    (p : 0<n) (h : Away n g₀) (r : Away n g₁)
    (f : Same (area x y s) (add f₁ (neg f₀)))
    (g : Same (area x y t) (add g₁ (neg g₀))) :
    Same (area x y (quotient_secant s t f₁ g₀ g₁))
      (add (mul f₁ (inv g₁)) (neg (mul f₀ (inv g₀)))) :=
  FiniteSecantProduct.change f (inverse p h r g)

#print axioms chain
#print axioms inverse
#print axioms quotient
end FiniteQuotientChange
