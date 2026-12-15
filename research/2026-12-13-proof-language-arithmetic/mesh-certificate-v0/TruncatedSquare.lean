import PacketFiniteBound
set_option autoImplicit false
namespace TruncatedSquare
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same delta)
open EndpointMotion (add)
open WindowSlope (area)
open SquareTiltFTC (sq)
open MovingWindow (atom)
open OrientedCut (neg)
variable {x y : Value}

def val (x : Value) := if 0<x.v then sq x else atom 0
def crossing (x y : Value) (h : 0<delta y x) : Value :=
  ⟨(y.v*y.v)*x.d, y.d*(delta y x), mulPos y.pos h⟩
private theorem gap_pos (hx : ¬0<x.v) (hy : 0<y.v) : 0<delta y x := by
  apply (gap _ _).mp
  have p := rightScale y.pos (order hx)
  rw [zeroTimes] at p
  exact weakStrict p (mulPos hy x.pos)

def sec (x y : Value) :=
  if hx:0<x.v then
    if hy:0<y.v then add x y else crossing y x (gap_pos hy hx)
  else
    if hy:0<y.v then crossing x y (gap_pos hx hy) else atom 0

private theorem cross_exact (hx : ¬0<x.v) (hy : 0<y.v) :
    Same (area x y (crossing x y (gap_pos hx hy))) (add (sq y) (neg (atom 0))) := by
  dsimp only [Same,area,crossing,add,AdjacentSplice.plus,OrientedCut.neg,sq,atom]
  rw [Int.neg_zero,zeroTimes,Int.add_zero]
  have unit (z : Int) : z*1=z := by rw [timesComm,Int.one_mul]
  rw [unit,unit]
  let D := delta y x
  let V := y.v*y.v
  change (D*(V*x.d))*(y.d*y.d)=V*((y.d*x.d)*(y.d*D))
  rw [←slide D V, timesComm D V, slide V D, slide V (D*x.d), slide D x.d,
    switch D x.d, switch D y.d, timesComm D y.d, timesComm y.d x.d, slide x.d]

theorem change (x y : Value) : Same (area x y (sec x y)) (add (val y) (neg (val x))) := by
  unfold sec val
  by_cases hx : 0<x.v
  · rw [dif_pos hx,if_pos hx]
    by_cases hy : 0<y.v
    · rw [dif_pos hy,if_pos hy]
      exact SquareTiltFTC.change_sq x y
    rw [dif_neg hy,if_neg hy]
    exact SignedQuotient.swap (cross_exact hy hx)
  rw [dif_neg hx,if_neg hx]
  by_cases hy : 0<y.v
  · rw [dif_pos hy,if_pos hy]
    exact cross_exact hx hy
  rw [dif_neg hy,if_neg hy]
  dsimp only [Same,area,add,AdjacentSplice.plus,OrientedCut.neg,atom]
  rw [Int.neg_zero,zeroTimes,Int.add_zero,Int.mul_zero,zeroTimes,zeroTimes]

private theorem pos_same (h : Same x y) : (0<x.v) ↔ (0<y.v) := by
  have e : x.v*y.d=y.v*x.d := h
  constructor
  · intro hx
    have u := mulPos hx y.pos
    rw [e,timesComm] at u
    exact reflectPos x.pos u
  intro hy
  have u := mulPos hy x.pos
  rw [←e,timesComm] at u
  exact reflectPos y.pos u

theorem respects (h : Same x y) : Same (val x) (val y) := by
  unfold val
  by_cases p : 0<x.v
  · rw [if_pos p,if_pos (pos_same h |>.mp p)]
    exact CubicTiltFTC.prod h h
  rw [if_neg p,if_neg (fun v => p (pos_same h |>.mpr v))]
  exact rfl

theorem diagonal (h : Same x y) : Same (sec x x) (sec y y) := by
  unfold sec
  by_cases p : 0<x.v
  · have q := (pos_same h).mp p
    rw [dif_pos p,dif_pos p,dif_pos q,dif_pos q]
    exact GaugeReplay.carryAdd h h
  have q := fun v => p ((pos_same h).mpr v)
  rw [dif_neg p,dif_neg p,dif_neg q,dif_neg q]
  exact rfl

def germ (x : Value) := if 0<x.v then add x x else atom 0

theorem germ_exact (x : Value) : sec x x=germ x := by
  unfold sec germ
  by_cases h : 0<x.v
  · rw [dif_pos h,dif_pos h,if_pos h]
  rw [dif_neg h,dif_neg h,if_neg h]

#print axioms germ_exact
#print axioms change
#print axioms respects
#print axioms diagonal
end TruncatedSquare
