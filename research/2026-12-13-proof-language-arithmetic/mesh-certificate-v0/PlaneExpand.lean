import PlaneDistance
set_option autoImplicit false
namespace PlaneTaylor
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (A B D norm one)
open SegmentFTC (along)
private theorem nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]
private theorem zero (x : Int) : 0+x=x := by rw [comm,Int.add_zero]
private theorem unit (x : Int) : x*1=x := by rw [timesComm,Int.one_mul]

theorem expand (p v : Vector) :
    ∃ k u r w h : Int, 0<k ∧ ∀ t : Value,
      D (denom (along p v t)) = k*t.d*t.d ∧
      A (denom (along p v t)) = t.d*(u*t.d+r*t.v) ∧
      B (denom (along p v t)) = t.d*(w*t.d+h*t.v) := by
  let x := v.1.d*p.1.d
  let y := v.2.d*p.2.d
  refine ⟨x*y,(x+ -(p.1.v*v.1.d))*y,-(v.1.v*p.1.d)*y,
    -(p.2.v*v.2.d)*x,-(v.2.v*p.2.d)*x,
    mulPos (mulPos v.1.pos p.1.pos) (mulPos v.2.pos p.2.pos),?_⟩
  intro t
  dsimp only [D,A,B,denom,SegmentFTC.diffV,one,PlanarAlgebra.pack,along,RealLinear.mul,
    EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg,x,y]
  simp only [Int.one_mul,unit,zeroTimes,zero,flipSum]
  constructor
  · apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  constructor
  · rw [comm (-_)]
    apply anti <;> simp only [distributeLeft,distribute,nt,timesNeg,asc,slide,switch,timesComm] <;> exact refl _
  rw [comm (-_)]
  apply anti <;> simp only [distributeLeft,distribute,nt,timesNeg,asc,slide,switch,timesComm] <;> exact refl _
#print axioms expand
end PlaneTaylor
