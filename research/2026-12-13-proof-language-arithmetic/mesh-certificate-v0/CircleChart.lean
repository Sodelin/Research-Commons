import PoleIntegral
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open SimplePole (mag pos K eight)
open WindowSlope (le area)
open AdjacentSplice (delta Same)
open MovingWindow (atom)
open PlanarFTC (Vector)
def X (t : Value) := t.d*t.d-t.v*t.v
def Y (t : Value) := 2*(t.d*t.v)
def point (t : Value) : Vector := PlanarAlgebra.pack (X t) (Y t) (mag t) (pos t)
def sq (a : Int) := a*a
def dX (x y : Value) := X y*mag x-X x*mag y
def dY (x y : Value) := Y y*mag x-Y x*mag y
def skew (x y : Value) := y.v*x.d+x.v*y.d
def along (x y : Value) := y.d*x.d-y.v*x.v

private theorem nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]
private theorem zero (x : Int) : 0+x=x := by rw [comm,Int.add_zero]
private theorem mix (a b c d : Int) : a*b*(c*d)=a*c*(b*d) := by rw [slide,switch b c,←slide]
private theorem remove (a b c : Int) : (a+b)-(c+b)=a-c := by
  rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]
  rfl
private theorem squareDiff (a b : Int) : (a-b)*(a+b)=a*a-b*b := by
  rw [subTimes,distribute,distribute,timesComm b a,comm (a*b) (b*b),remove]

theorem xgap (x y : Value) : dX x y= -(2*(delta y x*skew x y)) := by
  have f (a b c d : Int) : ((d+b)-(c+a))-((a+b)-(c+d))= -(2*(a-d)) := by
    have j (a b c d : Int) : a+b-(c+d)=a-d+(b-c) := by rw [subJoin,comm d c]
    rw [j,j a,remove,← diff d a,Int.sub_eq_add_neg,← flipSum,
      show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
  unfold dX X mag delta skew
  rw [subTimes,subTimes,distribute,distribute,distribute,distribute,squareDiff]
  apply Eq.trans _ (f (y.v*x.d*(y.v*x.d)) (y.d*y.d*(x.d*x.d)) (y.v*y.v*(x.v*x.v)) (x.v*y.d*(x.v*y.d)))
  apply anti <;> simp only [asc,slide,switch,timesComm] <;> exact refl _

theorem ygap (x y : Value) : dY x y=2*(delta y x*along x y) := by
  unfold dY Y mag delta along
  rw [slide,slide 2,←timesSub,distribute,distribute,subTimes,timesSub (y.v*x.d),timesSub (x.v*y.d)]
  have f (a b c d : Int) : a+b-(c+d)=(b-c)-(d-a) := by
    rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,Int.sub_eq_add_neg,
      flipSum,flipSum,Int.neg_neg,asc a,comm a,←asc b,asc (b+ -c)]
  rw [f]
  apply anti <;> simp only [asc,slide,switch,timesComm] <;> exact refl _

theorem lagrange (x y : Value) : sq (skew x y)+sq (along x y) = mag y*mag x := by
  have a (x y : Int) : sq (x+y)=sq x+sq y+(x*y+x*y) := by
    unfold sq
    rw [distributeLeft,distribute,distribute,timesComm y x,comm (x*y) (y*y),shuffle]
  have b (x y : Int) : sq (x-y)=sq x+sq y+ -(x*y+x*y) := by
    rw [Int.sub_eq_add_neg,a,timesNeg,←flipSum]
    unfold sq
    rw [nt,timesNeg,Int.neg_neg]
  have c : (y.v*x.d)*(x.v*y.d)=(y.d*x.d)*(y.v*x.v) := by
    apply anti <;> simp only [asc,slide,switch,timesComm] <;> exact refl _
  unfold skew along
  rw [a,b,c,shuffle,inverse,Int.add_zero]
  unfold mag sq
  rw [distributeLeft,distribute,distribute,←asc (_+_) (_*_) (_*_),comm (_+_) (_*_),←asc,←asc]
  apply anti <;> simp only [asc,slide,switch,timesComm] <;> exact refl _


theorem unit (x : Value) : sq (X x)+sq (Y x)=sq (mag x) := by
  have e := lagrange x x
  unfold skew along at e
  rw [timesComm x.v] at e
  unfold X Y
  rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul,comm]
  exact e

def distNum (x y : Value) := sq (dX x y)+sq (dY x y)
def distDen (x y : Value) := sq (mag y*mag x)
theorem chord (x y : Value) :
    distNum x y = sq (2*delta y x)*(mag y*mag x) := by
  have p (x y : Int) : sq (x*y)=sq x*sq y := mix _ _ _ _
  unfold distNum
  rw [xgap,ygap,←slide,←slide,show ∀ a, sq (-a)=sq a from
    fun a => by unfold sq;rw [nt,timesNeg,Int.neg_neg],p _ (skew x y),p _ (along x y),←distribute,lagrange]

-- Four rotations by a right angle. Cleared numerators at the same stock.
def turn (u : Int × Int) := (-u.2,u.1)
def corner (x : Value) := (X x,Y x)
def sqGap (u v : Int × Int) (m n : Int) := sq (u.1*n-v.1*m)+sq (u.2*n-v.2*m)
theorem rotation (u v : Int × Int) (m n : Int) :
    sqGap (turn u) (turn v) m n = sqGap u v m n := by
  dsimp only [turn,sqGap]
  rw [nt,nt,Int.sub_eq_add_neg,Int.neg_neg,comm (-_),comm]
  have e : v.2*m + -(u.2*n)= -(u.2*n-v.2*m) := (diff _ _).symm
  rw [e]
  unfold sq
  rw [nt,timesNeg,Int.neg_neg]

theorem endpoints :
    corner (atom 1)=(0,2) ∧ corner (atom 0)=(1,0) ∧
    mag (atom 1)=2 ∧ mag (atom 0)=1 := by decide

#print axioms unit
#print axioms chord
#print axioms rotation
#print axioms endpoints
#print axioms xgap
#print axioms ygap
#print axioms lagrange
end CircleChart
