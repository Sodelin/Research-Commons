import PlaneExpand
set_option autoImplicit false
namespace PlaneTaylor
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (A B D norm one quotient)
open PoleFixture (Box In)
open SegmentFTC (along)
open MovingWindow (atom)
open WindowSlope (le)
variable {p v z : Vector} {x y a b : Value} {k n c d u : Int}
private theorem nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]
private theorem square {a : Int} (h : a≠0) : 0<a*a := by
  by_cases p : 0<a
  · exact mulPos p p
  have q : a<0 := by
    by_cases g : a<0
    · exact g
    exact False.elim (h (anti (order p) (order g)))
  have r := (gap _ _).mp q
  rw [Int.sub_eq_add_neg,comm,Int.add_zero] at r
  have g := mulPos r r
  rw [nt,timesNeg,Int.neg_neg] at g
  exact g


private theorem nn (a : Int) : 0≤a*a := by
  by_cases e : a=0
  · rw [e,zeroTimes];exact refl _
  exact weak (square e)




def linear (u r : Int) (t : Value) := u*t.d+r*t.v
def quad (u r w h : Int) (t : Value) :=
  linear u r t * linear u r t + linear w h t * linear w h t

private theorem zero (x : Int) : 0+x=x := by rw [comm,Int.add_zero]
private theorem addnn {a b : Int} (x : 0≤a) (y : 0≤b) : 0≤a+b := by
  have t := orderJoin x y
  rw [Int.add_zero] at t
  exact t
private theorem prodnn {a b : Int} (x : 0≤a) (y : 0≤b) : 0≤a*b := by
  by_cases p : 0<a
  · have h := scale p y
    rw [Int.mul_zero] at h
    exact h
  rw [anti (order p) x,zeroTimes]
  exact refl _
private theorem shift {a b : Int} (h : a≤b) : 0≤b-a := by
  have u := orderJoin h (refl (-a))
  rw [PairArithmetic.inverse] at u
  exact u
private theorem unshift {a b : Int} (h : 0≤b-a) : a≤b := by
  have u := orderJoin h (refl a)
  rw [Int.sub_eq_add_neg,asc,comm (-a),PairArithmetic.inverse,Int.add_zero,zero] at u
  exact u

private theorem factor (a b : Int) : a*a-b*b=(a+b)*(a-b) := by
  rw [timesSub,distributeLeft,distributeLeft,timesComm b a,Int.sub_eq_add_neg,Int.sub_eq_add_neg,
      flipSum,comm (-(a*b)) (-(b*b)),shuffle,PairArithmetic.inverse,Int.add_zero]

private theorem delta (u r : Int) (x y : Value) :
    linear u r y*x.d-linear u r x*y.d=r*(y.v*x.d-x.v*y.d) := by
  unfold linear
  rw [distributeLeft,distributeLeft,slide,slide u, timesComm y.d x.d,
      Int.sub_eq_add_neg,flipSum,shuffle,PairArithmetic.inverse,zero,slide,slide,timesSub]
  rfl

private theorem comp (u r : Int) (x y : Value) :
    (linear u r y*linear u r y)*(x.d*x.d)-(linear u r x*linear u r x)*(y.d*y.d)=
    (linear u r y*r*x.d+linear u r x*r*y.d)*(y.v*x.d-x.v*y.d) := by
  have mix (a b : Int) : a*a*(b*b)=(a*b)*(a*b) := by rw [slide,switch a b,←slide]
  rw [mix,mix,factor,delta,← slide,distributeLeft,slide,slide (linear u r x),timesComm x.d r,
    timesComm y.d r,←slide,←slide]

private theorem slope (u r w h : Int) (x : Value) :
    linear u r x*r + linear w h x*h = linear (u*r+w*h) (r*r+h*h) x := by
  unfold linear
  rw [distributeLeft,distributeLeft,shuffle]
  apply anti <;> simp only [distribute,distributeLeft,slide,switch,timesComm] <;> exact refl _

theorem quadratic_gap (u r w h : Int) (x y : Value) :
    quad u r w h y*(x.d*x.d)-quad u r w h x*(y.d*y.d)=
    (linear (u*r+w*h) (r*r+h*h) y*x.d + linear (u*r+w*h) (r*r+h*h) x*y.d)*
      (y.v*x.d-x.v*y.d) := by
  unfold quad
  rw [distributeLeft,distributeLeft,← PairArithmetic.subJoin,comp,comp,←distributeLeft,shuffle,
    ← distributeLeft _ _ x.d,← distributeLeft _ _ y.d,slope,slope]


private theorem changeSide {a b c d : Int} (h : a-b=c*d)
    (e : 0≤b*d) (p : 0≤c) : 0≤(a+b)*d := by
  have q := addnn (prodnn p (nn d)) e
  rw [← slide,← h,subTimes,Int.sub_eq_add_neg,asc,comm (-_),PairArithmetic.inverse,Int.add_zero] at q
  rw [distributeLeft]
  exact addnn q e

private theorem projection (u r w h : Int) (_e : In a b x)
    (test : ∀ y, In a b y → 0≤linear (u*r+w*h) (r*r+h*h) x*(y.v*x.d-x.v*y.d)) :
    ∀ y, In a b y → quad u r w h x*(y.d*y.d) ≤ quad u r w h y*(x.d*x.d) := by
  intro y ey
  apply unshift
  rw [quadratic_gap]
  apply changeSide (delta _ _ x y) _ (addnn (nn r) (nn h))
  have q := rightScale y.pos (test y ey)
  rw [zeroTimes,slide,timesComm _ y.d,←slide] at q
  exact q

private theorem sign {m n : Int} (h : m≤0) (p : n≤0) : 0≤m*n := by
  have t := prodnn (shift h) (shift p)
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,zero,zero,nt,timesNeg,Int.neg_neg] at t
  exact t

theorem attained (u r w h : Int) (ab : le a b) :
    ∃ x, In a b x ∧ ∀ y, In a b y → quad u r w h x*(y.d*y.d) ≤ quad u r w h y*(x.d*x.d) := by
  let m := u*r+w*h
  let n := r*r+h*h
  have ea : In a b a := ⟨refl _,ab⟩
  have eb : In a b b := ⟨ab,refl _⟩
  by_cases i : linear m n a < 0
  · by_cases j : 0 < linear m n b
    · have np : 0<n := by
        by_cases l : 0<n
        · exact l
        have e := delta m n a b
        have g : n=0 := anti (order l) (addnn (nn r) (nn h))
        rw [show n*(b.v*a.d-a.v*b.d)=0 by rw [g,zeroTimes]] at e
        have v := rightScale b.pos (weak i)
        rw [zeroTimes] at v
        have t := ltScale a.pos j
        rw [Int.mul_zero,timesComm] at t
        have d := (gap _ _).mp (weakStrict v t)
        rw [e] at d
        exact False.elim (noLt (refl 0) d)
      let x : Value := ⟨-m,n,np⟩
      have l : le a x := by
        change a.v*n≤ -m*a.d
        change m*a.d+n*a.v < 0 at i
        have g := orderJoin (weak i) (refl (-(m*a.d)))
        rw [comm (m*a.d),asc,PairArithmetic.inverse,Int.add_zero,zero,timesComm n] at g
        rw [nt]
        exact g
      have z : le x b := by
        change -m*b.d≤b.v*n
        change 0 < m*b.d+n*b.v at j
        have g := orderJoin (weak j) (refl (-(m*b.d)))
        rw [zero,comm (m*b.d),asc,PairArithmetic.inverse,Int.add_zero,timesComm n] at g
        rw [nt]
        exact g
      refine ⟨x,⟨l,z⟩,projection u r w h ⟨l,z⟩ ?_⟩
      intro y _
      have q : linear m n x=0 := by
        change m*n+n*(-m)=0
        rw [timesNeg,timesComm n,PairArithmetic.inverse]
      rw [show linear (u*r+w*h) (r*r+h*h) x = 0 from q,zeroTimes]
      exact refl _
    refine ⟨b,eb,projection u r w h eb ?_⟩
    intro y ey
    apply sign (order j)
    have k := orderJoin ey.2 (refl (-(b.v*y.d)))
    rw [PairArithmetic.inverse] at k
    exact k
  refine ⟨a,ea,projection u r w h ea ?_⟩
  intro y ey
  exact prodnn (order i) (shift ey.1)
#print axioms quadratic_gap
#print axioms attained
end PlaneTaylor
