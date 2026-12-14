import CircleTransition
set_option autoImplicit false
namespace CircleTransition
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CutHost (Point rat)
open CircleCover (Axis front lateral forward cross reflect lookup)
open CircleSigned (Snap Readout inverseScale)
open OrientedCut (neg involution)
open CircleChart (point X Y stock_pos sq)
open SimplePole (mag)
open AdjacentSplice (Same)
variable {i j : Axis} {A B T U : Point} {x y t u : Value} {k : Int}


def step (t : Value) (h : 0≤t.v) : Value :=
  ⟨t.v-t.d,t.d+t.v,stock_pos t.pos h⟩

private theorem shift (a b : Int) : (a-b)*(a+b)=a*a-b*b := by
  rw [subTimes,distribute,distribute,timesComm b a,comm (a*b) (b*b),
    Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]
  rfl

theorem step_exact (h : 0≤t.v) :
    X (step t h)=2*Y t ∧ Y (step t h)= -(2*X t) ∧ mag (step t h)=2*mag t := by
  have add (x y : Int) : (x+y)*(x+y)=x*x+y*y+(x*y+x*y) := by
    rw [distributeLeft,distribute,distribute,timesComm y x,comm (x*y) (y*y),shuffle]
  have sub (x y : Int) : (x-y)*(x-y)=x*x+y*y+ -(x*y+x*y) := by
    rw [Int.sub_eq_add_neg,add,timesNeg x,←flipSum,timesNeg,timesComm (-y),timesNeg,Int.neg_neg]
  dsimp only [X,Y,mag,step]
  rw [add,sub,comm (t.v*t.v),timesComm t.v t.d]
  constructor
  · rw [Int.sub_eq_add_neg,flipSum,Int.neg_neg,shuffle,inverse,comm 0,Int.add_zero,
      show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul,distributeLeft,Int.one_mul]
  constructor
  · rw [timesComm (t.d+t.v),comm t.d t.v,shift,←diff,timesNeg]
  rw [shuffle,comm (-_),inverse,Int.add_zero,show (2:Int)=1+1 from rfl,
    distributeLeft,Int.one_mul]

theorem lookup_exact (i : Axis) (h : 0≤t.v) : Same (change i (next i) t) (step t h) := by
  have y : 0≤Y t := CircleChart.nonneg (weak (positive 1)) (CircleChart.nonneg (weak t.pos) h)
  have a : CircleSigned.front (point t).2=(point t).2 := by
    unfold CircleSigned.front
    rw [if_neg (noLt (show 0≤(point t).2.v from y))]
  have m : mag t+Y t=(t.d+t.v)*(t.d+t.v) := by
    unfold mag Y
    rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul,distributeLeft t.d t.v,
      distribute t.d,distribute t.v,timesComm t.v t.d,comm (t.d*t.v) (t.v*t.v),shuffle (t.d*t.d),
      comm (t.v*t.v) (t.d*t.d)]
  have x : -X t=(t.v-t.d)*(t.d+t.v) := by
    rw [X,diff,comm t.d t.v,shift]
  unfold change lookup
  rw [(quarter t i).1,(quarter t i).2]
  unfold CircleSigned.decode
  change (CircleSigned.front (point t).2).d*(-X t)*(t.d+t.v) =
    (t.v-t.d)*(((CircleSigned.front (point t).2).d+(CircleSigned.front (point t).2).v)*mag t)
  rw [a]
  change mag t*(-X t)*(t.d+t.v)=(t.v-t.d)*((mag t+Y t)*mag t)
  rw [x,m]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

theorem shifted (hk : 0<k) (c : At A B i T) (d : At A B (next i) U)
    (s : Snap (need k) T t) (v : 0≤t.v) :
    Snap k U (step t v) :=
  CircleSigned.recode hk (transport hk c d s) (lookup_exact i v)

theorem positive_input (hk : 0<k) (c : At A B i T)
    (o : CircleCover.Open (front A B (next i))) (s : Snap (need k) T t) :
    0<t.v := by
  obtain ⟨p,q⟩ := global_snap (CircleSigned.demand_pos (mulPos (positive 1) hk)) c s
  have r := (CircleCover.spin (next i) p q).1
  rw [(quarter t i).1] at r
  have b : 8≤inverseScale k := scale (positive 1) (scale (positive 1) (scale (positive 1)
    (show 1≤k from hk)))
  have f := (CircleCover.margin o b r.2.2).1
  have y : 0<Y t := by
    apply reflectPos (show (0:Int)<8 from positive 7)
    rw [timesComm]
    exact tri (mulPos (positive 1) (SimplePole.pos t)) (weak f)
  exact reflectPos t.pos (reflectPos (positive 1) y)

theorem open_transition (hk : 0<k) (c : At A B i T) (d : At A B (next i) U)
    (o : CircleCover.Open (front A B (next i))) (s : Snap (need k) T t) :
    ∃ v : 0<t.v, Snap k U (step t (weak v)) :=
  ⟨positive_input hk c o s,shifted hk c d s _⟩

theorem fixture :
    Same (step ⟨4,7,positive 6⟩ (weak (positive 3))) ⟨-3,11,positive 10⟩ := by
  unfold Same;decide

#print axioms step_exact
#print axioms shifted
#print axioms positive_input
#print axioms open_transition
#print axioms fixture
#print axioms lookup_exact
end CircleTransition
