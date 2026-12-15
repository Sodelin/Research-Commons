import SquareTagIntegration
set_option autoImplicit false
namespace SquareWidthRank
open ModulusZone (Value)
open MovingWindow (atom)
open OrientedCut (neg)
open EndpointMotion (add)
open RealLinear (mul)
open WindowSlope (le)
open CutAudit (lt)
open LengthWeightedGrid (inverse_rank)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
variable {x y : Value} {B m : Int}

def rank (B m : Int) := B*m+1

private theorem coefficient (hB : 0≤B) (hm : 0<m) : 0≤B*m := by
  have t := scale hm hB
  rw [timesComm m 0,zeroTimes,timesComm m B] at t
  exact t

theorem rank_pos (hB : 0≤B) (hm : 0<m) : 0<rank B m := by
  dsimp only [rank]
  have p := orderJoin (coefficient hB hm) (refl (1:Int))
  rw [comm 0 1,Int.add_zero] at p
  exact weakStrict (refl _) (tri (positive 0) p)

theorem budget (hm : 0<m) (hxy : lt x y)
    (fine : ¬Sep (rank B m) x y) :
    le (mul (add y (neg x)) (atom B)) (inverse_rank m hm) := by
  have d : 0<y.v*x.d-x.v*y.d := (gap _ _).mp hxy
  have step : B*m ≤ rank B m := by
    dsimp only [rank]
    have p := orderJoin (refl (B*m)) (weak (positive 0))
    rw [Int.add_zero] at p
    exact p
  have cap : (B*m)*(y.v*x.d-x.v*y.d) ≤ x.d*y.d := by
    apply order
    intro bad
    exact fine (tri (weak bad) (rightScale d step))
  dsimp only [le,atom,inverse_rank,mul,add,AdjacentSplice.plus,OrientedCut.neg]
  rw [timesComm (-x.v) y.d,timesNeg,timesComm y.d x.v,←Int.sub_eq_add_neg]
  conv => lhs; simp only [timesComm,slide,switch]
  rw [Int.one_mul,timesComm (_*_) 1,Int.one_mul]
  conv at cap => lhs; simp only [timesComm,slide,switch]
  rw [timesComm y.d x.d]
  exact cap

#print axioms rank_pos
#print axioms budget
end SquareWidthRank
