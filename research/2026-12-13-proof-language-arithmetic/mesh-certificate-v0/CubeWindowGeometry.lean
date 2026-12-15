import LocalSquareSubstitution
import CubicTiltFTC
set_option autoImplicit false
namespace CubeWindowGeometry
open ModulusZone (Value)
open CutAudit (lt)
open WindowSlope (le)
open MovingWindow (atom Near)
open RelationalTail (Sep)
open SignedOrderCore PairArithmetic
open CubicTiltFTC (cube)
variable {x y : Value}

private theorem coord_lo (h : le (atom 1) x) : x.d≤x.v := by
  change 1*x.d≤x.v*1 at h
  rwa [Int.one_mul,timesComm x.v 1,Int.one_mul] at h

private theorem coord_hi (h : le x (atom 2)) : x.v≤2*x.d := by
  change x.v*1≤2*x.d at h
  rwa [timesComm x.v 1,Int.one_mul] at h

private theorem sum_pos {x y : Int} (a : 0<x) (b : 0<y) : 0<x+y :=
  tri a (FiniteModulusSum.int_sum x y a b).1

private theorem cancel_pair (u v w t : Int) : u+v+w-(t+u+v)=w-t := by
  rw [asc t u v,comm (u+v) w,Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]
  rfl

theorem factor (p q : Int) : (q-p)*(p*p+p*q+q*q) = q*q*q-p*p*p := by
  conv =>
    lhs
    rw [subTimes, distribute, distribute, distribute, distribute]
    simp only [slide,timesComm,switch]
  conv =>
    rhs
    simp only [slide,timesComm,switch]
  exact cancel_pair _ _ _ _

private theorem group (a b : Int) : (a*a*a)*(b*b*b)=(a*b)*(a*b)*(a*b) := by
  conv =>
    lhs
    simp only [slide,timesComm,switch]
  conv =>
    rhs
    simp only [slide,timesComm,switch]

theorem positive_order (hx : le (atom 1) x) (p : lt x y) : lt (cube x) (cube y) := by
  let P := x.v*y.d
  let Q := y.v*x.d
  let D := x.d*y.d
  have A : 0<P := tri (mulPos x.pos y.pos) (rightScale y.pos (coord_lo hx))
  have B : 0<Q := tri A (weak p)
  have N : 0<Q-P := (gap _ _).mp p
  have S : 0<P*P+P*Q+Q*Q := sum_pos (sum_pos (mulPos A A) (mulPos A B)) (mulPos B B)
  have F := mulPos N S
  change (x.v*x.v*x.v)*(y.d*y.d*y.d) < (y.v*y.v*y.v)*(x.d*x.d*x.d)
  rw [group,group]
  exact (gap _ _).mpr (factor P Q ▸ F)

theorem positive_weak (hx : le (atom 1) x) (p : le x y) : le (cube x) (cube y) := by
  by_cases h : x.v*y.d<y.v*x.d
  · exact weak (positive_order hx h)
  have e : AdjacentSplice.Same x y := anti p (order h)
  exact Spike.Stack.asle (CubicTiltFTC.prod (CubicTiltFTC.prod e e) e)

private theorem raw_cap (p q d : Int) (hp : 0<p) (hq : 0<q) (hd : 0<d)
    (p2 : p≤2*d) (q2 : q≤2*d) :
    p*p+p*q+q*q≤12*(d*d) := by
  have z : 0<2*d := mulPos (positive 1) hd
  have pP : p*p≤(2*d)*(2*d) :=
    tri (scale hp p2) (rightScale z p2)
  have qQ : q*q≤(2*d)*(2*d) :=
    tri (scale hq q2) (rightScale z q2)
  have pQ : p*q≤(2*d)*(2*d) :=
    tri (scale hp q2) (rightScale z p2)
  have E : (2*d)*(2*d)=(4:Int)*(d*d) := by
    exact (Spike.Stack.mix 2 d 2 d)
  rw [E] at pP qQ pQ
  have e := orderJoin (orderJoin pP pQ) qQ
  rw [←distributeLeft,←distributeLeft,show (4:Int)+4+4=12 from rfl] at e
  exact e

/-- Positive cubic map on [1,2]: actual target separation at rank j
    forces source separation at rank 12j, without selecting a derivative. -/
theorem fine_twelve {j : Int} (hj : 0<j) (h1 : le (atom 1) x) (xy : lt x y)
    (xb : le x (atom 2)) (yb : le y (atom 2)) :
    Sep j (cube x) (cube y) → Sep (12*j) x y := by
  let P := x.v*y.d
  let Q := y.v*x.d
  let D := x.d*y.d
  let N := Q-P
  let S := P*P+P*Q+Q*Q
  have d : 0<D := mulPos x.pos y.pos
  have p : 0<P := tri d (rightScale y.pos (coord_lo h1))
  have q : 0<Q := tri p (weak xy)
  have n : 0<N := (gap _ _).mp xy
  have p2 := rightScale y.pos (coord_hi xb)
  have q2 := rightScale x.pos (coord_hi yb)
  rw [slide 2 x.d] at p2
  rw [slide 2 y.d,timesComm y.d x.d] at q2
  have cap := raw_cap P Q D p q d p2 q2
  intro h
  change (x.d*x.d*x.d)*(y.d*y.d*y.d) ≤
    j*((y.v*y.v*y.v)*(x.d*x.d*x.d)-(x.v*x.v*x.v)*(y.d*y.d*y.d)) at h
  rw [group,group,group,←factor] at h
  have H : D*D*D≤j*(N*S) := h
  have T := tri H (scale hj (scale n cap))
  change D≤(12*j)*N
  apply unscale (mulPos d d)
  rw [timesComm (D*D) D]
  have E : j*(N*(12*(D*D)))=(D*D)*((12*j)*N) := by
    conv => lhs; simp only [slide,timesComm,switch]
    conv => rhs; simp only [slide,timesComm,switch]
  exact E ▸ (slide D D D ▸ T)

theorem mapped_window {a b : Value} (p : LocalSquareSubstitution.Enclosed a b)
    (l : le a x) (r : lt x y) (s : le y b) :
    le (cube a) (cube x) ∧ lt (cube x) (cube y) ∧ le (cube y) (cube b) :=
  ⟨positive_weak p.1 l,
    positive_order (Spike.Stack.transV p.1 l) r,
    positive_weak (Spike.Stack.transV p.1 (Spike.Stack.transV l (weak r))) s⟩

#print axioms factor
#print axioms positive_order
#print axioms positive_weak
#print axioms fine_twelve
#print axioms mapped_window
end CubeWindowGeometry
