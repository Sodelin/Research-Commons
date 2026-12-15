import QuadraticTiltFTC
set_option autoImplicit false
namespace CubicIdentity
set_option maxHeartbeats 3500000
open ModulusZone (Value)
open WindowSlope (area)
open RealLinear (mul)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic

private theorem negMul (a b : Int) : (-a)*b = -(a*b) := by
  rw [timesComm (-a) b,timesNeg,timesComm b a]

private theorem elide (u v w x : Int) : u+v+w-(x+u+v) = w + -x := by
  rw [asc x u v,comm (u+v) w,Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]

theorem identity (x y : Value) :
    Same (area x y (add (add (mul x x) (mul x y)) (mul y y)))
      (add (mul (mul y y) y) (neg (mul (mul x x) x))) := by
  dsimp only [Same,area,AdjacentSplice.delta,add,AdjacentSplice.plus,OrientedCut.neg,mul]
  simp only [subTimes,timesSub,distribute,distributeLeft,negMul,timesNeg,slide,switch,timesComm]
  exact elide _ _ _ _

#print axioms identity
end CubicIdentity
