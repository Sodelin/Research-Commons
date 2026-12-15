import SpikeWaveDerivative
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (rat)
open ModulusZone (Value)
open OrientedCut (neg)
open EndpointMotion (add)
open SignedOrderCore PairArithmetic

def slopeValue (n : Nat) : Value :=
  ⟨polarity n,dyadicDen (n+1),(val (n+1)).pos⟩

theorem shell_slope_normal (n : Nat) : CutHost.Same (rat (diff n)) (rat (slopeValue n)) := by
  apply stock_rat
  unfold AdjacentSplice.Same diff high low slopeValue polarity
  cases e : even n
  · change (1*dyadicDen n + -1*dyadicDen (n+1))*dyadicDen (n+1)
      = (-1:Int)*(dyadicDen (n+1)*dyadicDen n)
    rw [Int.one_mul, timesComm (-1),timesNeg,timesComm (dyadicDen (n+1)) 1,Int.one_mul]
    have x : dyadicDen n + -dyadicDen (n+1) = -dyadicDen n := by
      rw [dyadicDen,flipSum,←asc,inverse]
      rw [comm 0,Int.add_zero]
    rw [x,timesComm (-dyadicDen n),timesNeg,timesComm (-1),timesNeg,timesComm _ (1:Int),Int.one_mul]
  · change (1*dyadicDen (n+1) + -1*dyadicDen n)*dyadicDen (n+1)
      = (1:Int)*(dyadicDen n*dyadicDen (n+1))
    rw [Int.one_mul,Int.one_mul,timesComm (-1),timesNeg,timesComm (dyadicDen n) 1,Int.one_mul]
    rw [dyadicDen,asc,inverse,Int.add_zero]

#print axioms shell_slope_normal
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
