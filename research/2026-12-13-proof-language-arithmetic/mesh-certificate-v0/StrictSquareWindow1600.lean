import RationalSquareObstruction1555
set_option autoImplicit false
namespace StrictSquareWindow
open ModulusZone (Value)
open CutAudit (lt)
open RealLinear (mul)
open SignedOrderCore PairArithmetic
variable {x y : Value}

theorem strictly_increasing (hx : 0<x.v) (h : lt x y) :
    lt (mul x x) (mul y y) := by
  let p := x.v*y.d
  let q := y.v*x.d
  have pq : p<q := h
  have p0 : 0<p := mulPos hx y.pos
  have q0 : 0<q := weakStrict (weak p0) pq
  have l := ltScale p0 pq
  have r := ltScale q0 pq
  rw [timesComm q p] at r
  have z : p*p < q*q := weakStrict (weak l) r
  dsimp only [lt,mul]
  have grouping (a b : Int) : (a*a)*(b*b)=(a*b)*(a*b) := by
    rw [slide, switch a b b, ←slide]
  rw [grouping,grouping]
  exact z

theorem obstruction_even_if_increasing {G : RationalDensity.Graph}
    (tags : ∀ x v,G x v→RationalSquareObstruction.OddTag x) (x y : Value)
    (hx : 0<x.v) (h : lt x y) :
    lt (mul x x) (mul y y) ∧
      ¬RelationalTail.Supply (OrdinaryTag.ordinary (RationalSquareObstruction.squarePulled G) x y) :=
  ⟨strictly_increasing hx h,RationalSquareObstruction.no_readout tags x y⟩

#print axioms strictly_increasing
#print axioms obstruction_even_if_increasing
end StrictSquareWindow
