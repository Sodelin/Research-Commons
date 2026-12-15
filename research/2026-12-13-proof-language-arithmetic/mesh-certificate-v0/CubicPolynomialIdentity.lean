import CubicTiltFTC
set_option autoImplicit false
namespace CubicPolynomialIdentity
open ModulusZone (Value)
open WindowSlope (area)
open SignedOrderCore
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open RealLinear (mul)
open GaugeReplay (carryAdd)
open Spike.Stack (exchange negative)

def primitive (A B C D x : Value) :=
  add (mul (CubicTiltFTC.cube x) A) (QuadraticTiltFTC.poly B C D x)
def secant (A B C x y : Value) :=
  add (mul (CubicTiltFTC.sec x y) A) (QuadraticTiltFTC.sec B C (add x y))

theorem scaled (x y A : Value) :
    Same (area x y (mul (CubicTiltFTC.sec x y) A))
      (add (mul (CubicTiltFTC.cube y) A) (neg (mul (CubicTiltFTC.cube x) A))) := by
  have r : area x y (mul (CubicTiltFTC.sec x y) A) =
      mul (area x y (CubicTiltFTC.sec x y)) A := by
    dsimp only [area,mul]
    congr 1 <;> exact (slide _ _ _).symm
  rw [r]
  exact same_trans (QuadraticTiltFTC.cm (CubicIdentity.identity x y) A) (QuadraticTiltFTC.dist _ _ _)

theorem exact_change (A B C D x y : Value) :
    Same (area x y (secant A B C x y))
      (add (primitive A B C D y) (neg (primitive A B C D x))) := by
  have q := same_trans (GaugeLedger.linear x y (mul (CubicTiltFTC.sec x y) A)
      (QuadraticTiltFTC.sec B C (add x y)))
    (carryAdd (scaled x y A) (QuadraticTiltFTC.identity B C D x y))
  rw [exchange,←negative] at q
  exact q

#print axioms scaled
#print axioms exact_change
end CubicPolynomialIdentity
