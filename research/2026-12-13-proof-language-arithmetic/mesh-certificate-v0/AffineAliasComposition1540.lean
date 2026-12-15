import AffineSaturatedTransport
import AffinePullbackComposition
set_option autoImplicit false
namespace AffineAliasComposition
open ModulusZone (Value)
open RationalDensity (Graph)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open PolynomialAffineCompiler (affine)
open AffinePullbackComposition (shift scale input)
open RealLinear (mul)
open AffineSaturatedTransport (AliasMatches)
open SignedOrderCore PairArithmetic
variable {E H G : Graph} {r s u v : Value}

private theorem mul_assoc (a b c : Value) : mul (mul a b) c = mul a (mul b c) := by
  dsimp only [mul]
  congr 1 <;> exact slide _ _ _

private theorem mul_comm (a b : Value) : mul a b = mul b a := by
  dsimp only [mul]
  congr 1 <;> exact timesComm _ _

theorem compose (p : AliasMatches r s H G) (q : AliasMatches u v E H) :
    AliasMatches (shift r s u) (scale s v) E G := by
  intro x f hx
  obtain ⟨b,y,hy,ey,eb⟩ := q x f hx
  obtain ⟨c,z,hz,ez,ec⟩ := p y b hy
  have jt : Same (affine r s y) (affine r s (affine u v x)) := GaugeReplay.carryAdd rfl (QuadraticTiltFTC.cm ey s)
  have jf := QuadraticTiltFTC.cm ec v
  rw [mul_assoc,mul_comm s v] at jf
  exact ⟨c,z,hz,same_trans ez (same_trans jt (input r s u v x)),same_trans eb jf⟩

/-- Coordinate aliases and ordinate aliases need not be erased by picking
    representatives before a signed analytic substitution is composed. -/
theorem compose_pos (p : AliasMatches r s H G) (q : AliasMatches u v E H)
    {x y : Value} (hs : 0<(scale s v).v)
    (h : RelationalTail.Supply (OrdinaryTag.ordinary E x y))
    (g : OrdinaryFreeSeam.Integrates G (affine (shift r s u) (scale s v) x)
      (affine (shift r s u) (scale s v) y)) :
    OrdinaryFreeSeam.Integrates E x y ∧ NamedGraph.Agree
      (OrdinaryTag.ordinary E x y)
      (OrdinaryTag.ordinary G (affine (shift r s u) (scale s v) x)
        (affine (shift r s u) (scale s v) y)) :=
  AffineSaturatedTransport.recover_pos (compose p q) hs h g

#print axioms compose
#print axioms compose_pos
end AffineAliasComposition
