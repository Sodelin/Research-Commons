import PolynomialForwardOptimum1755
set_option autoImplicit false
namespace PolynomialSharpChart
open ModulusZone (Value)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open NonnegativePolynomialChart (Active Nonnegative)
open PolynomialWidth (Term eval deriv)
open PolynomialTangentRank (ceiling ceiling_iff)
open CofinalChart (Chart)
open PolynomialForwardOptimum (Uniform)

def forwardFactor (A : Value) (l : List Term) (b : Value) : Int :=
  ceiling (deriv A l b).v (deriv A l b).d

def inverseFactor (A : Value) (l : List Term) (a : Value) : Int :=
  ceiling (deriv A l a).d (deriv A l a).v

theorem forward_minimal (C A : Value) (l : List Term) (H : Nonnegative l)
    {a b : Value} (ha : 0<a.v) (ab : lt a b) {D : Int} (hD : 0<D) :
    Uniform (eval C A l) a b D ↔ forwardFactor A l b ≤ D :=
  (PolynomialForwardOptimum.exact C A l H ha ab hD).trans
    (ceiling_iff (deriv A l b).pos).symm

theorem forward_positive (A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l)
    (act : Active A l) {a b : Value} (ha : 0<a.v) (ab : lt a b) :
    0<forwardFactor A l b := by
  let s := deriv A l b
  have q' : a.v*b.d≤b.v*a.d := weak ab
  rw [timesComm b.v a.d] at q'
  have bp : 0<b.v := reflectPos a.pos (tri (mulPos ha b.pos) q')
  have p := PositivePolynomialSecant.deriv_positive A l hA H act bp
  have R : s.v≤(forwardFactor A l b)*s.d := (ceiling_iff s.pos).mp (refl _)
  have q := tri p R
  rw [timesComm (forwardFactor A l b)] at q
  exact reflectPos s.pos q

def chart (C A : Value) (l : List Term) (hA : 0≤A.v) (H : Nonnegative l)
    (act : Active A l) {a b : Value} (ha : 0<a.v) (ab : lt a b) :
    Chart (eval C A l) a b :=
  let c := BoundedPolynomialChart.optimal_chart C A l hA H act ha ab
  let F := forwardFactor A l b
  let f0 := forward_positive A l hA H act ha ab
  let Fok := (forward_minimal C A l H ha ab f0).mpr (refl _)
  ⟨c.ordered,c.weak_order,c.strict_order,fun j hj=>⟨j*F,mulPos hj f0,Fok j hj⟩,c.inverse_modulus⟩

#print axioms forward_minimal
#print axioms forward_positive
#print axioms chart
end PolynomialSharpChart

