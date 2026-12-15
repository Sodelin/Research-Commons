import SpikeLadderMidpoint
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
open CutHost (Point rat less)
open RateGate (Ready)
open ModulusZone (Value)
open CircleCover (reflect)
local infixl:65 " ⊞ " => plusPoint
local infix:50 " ≡ₚ " => CutHost.Same

namespace Segment
variable {L : PeakLadder} (c : Segment L)



open SignedOrderCore PairArithmetic



def halfRead (a b : Value) : Value :=
  let r := EndpointMotion.add a b
  ⟨r.v,2*r.d,mulPos (positive 1) r.pos⟩

theorem half_read (a b : Value) :
    (rat (halfRead a b) ⊞ rat (halfRead a b)) ≡ₚ (rat a ⊞ rat b) := by
  let r := EndpointMotion.add a b
  let h := halfRead a b
  apply via (ratPlus h h)
  refine via (stock_rat (q:=r) ?_) (back (ratPlus a b))
  have v (n : Int) : n+n=n*2 := by
    change n+n=n*(1+1)
    rw [distribute,timesComm n 1,Int.one_mul]
  change (r.v*(2*r.d)+r.v*(2*r.d))*r.d = r.v*((2*r.d)*(2*r.d))
  rw [v,slide,slide]

theorem half_pos (a b : Value) (p : 0 < (EndpointMotion.add a b).v) :
    less origin (rat (halfRead a b)) := by
  apply CutHost.embed.mpr
  change (0:Int)*(halfRead a b).d < (EndpointMotion.add a b).v*1
  rw [zeroTimes,timesComm _ 1,Int.one_mul]
  exact p

def selectMidpoint (k : Nat) (u l a b : Value) (p : 0 < (EndpointMotion.add a b).v)
    (um : ¬less (rat u) c.m) (lr : ¬less (L.reading (k+2)) (rat l))
    (ua : ¬less (c.m ⊞ rat a) (rat u)) (lb : ¬less (rat l ⊞ rat b) (L.reading (k+2))) :
    {d : Division origin c.tip // cutCount d = k+1 ∧ c.Optimal k (variation d c.full ⊞ (rat a ⊞ rat b))} :=
  ⟨c.choose k (midBit u l (halfRead a b)), (c.choice k _).1,
    c.midpoint k u l _ (half_pos a b p) (half_read a b) um lr ua lb⟩

#print axioms half_read
#print axioms selectMidpoint
end Segment
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs.PeakLadder
