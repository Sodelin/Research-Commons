import PlaneTaylor
set_option autoImplicit false
namespace PlaneTaylor
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV mul A B D R I pack one zero norm quotient)
open SegmentMesh (plus coord)
open SegmentFTC (diffV carry)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeReplay (carryAdd)
open CrossingChord (distributive undo)
variable {x y z w u v p q : Vector} {s : Int}


private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _


private theorem aassoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _


private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [aassoc,←aassoc b,sym b c,aassoc c,←aassoc]



theorem subEq (h : EqV x y) (g : EqV z w) : EqV (diffV x z) (diffV y w) := by
  have n {a b : Value} (f : Same a b) : Same (neg a) (neg b) := by
    dsimp only [Same,OrientedCut.neg]
    rw [timesComm (-a.v),timesNeg,timesComm b.d,timesComm (-b.v),timesNeg,timesComm a.d,
      show a.v*b.d=b.v*a.d from f]
  exact ⟨carryAdd h.1 (n g.1),carryAdd h.2 (n g.2)⟩

theorem subJoin (x y z w : Vector) :
    EqV (plus (diffV x y) (diffV z w)) (diffV (plus x z) (plus y w)) := by
  have n (a b : Value) : add (neg a) (neg b) = neg (add a b) := by
    unfold add AdjacentSplice.plus OrientedCut.neg
    congr 1
    rw [timesComm (-a.v),timesNeg,timesComm b.d,timesComm (-b.v),timesNeg,timesComm a.d b.v,flipSum]
  dsimp only [EqV,plus,diffV]
  rw [exchange,n,exchange x.2,n]
  exact ⟨rfl,rfl⟩

theorem sum (x y z : Vector) :
    EqV (plus (diffV y x) (diffV z y)) (diffV z x) :=
  ⟨undo rfl _ _,undo rfl _ _⟩

theorem keep (c : Vector) (e : EqV (mul s x y) (diffV z w)) :
    EqV (mul s x (mul s c y)) (diffV (mul s c z) (mul s c w)) := by
  apply chain (rev (assoc s x c y))
  rw [commute s x c]
  exact chain (assoc _ _ _ _) (chain (carry s c e) (subMul s c z w))

def cube (s : Int) (x : Vector) := mul s x (mul s x x)
def sqSum (s : Int) (x y : Vector) := plus (mul s x x) (plus (mul s x y) (mul s y y))

theorem cubeSlope (s : Int) (x y : Vector) :
    EqV (mul s (diffV y x) (sqSum s x y)) (diffV (cube s y) (cube s x)) := by
  have e (b : Vector) : EqV (mul s (diffV y x) b) (diffV (mul s y b) (mul s x b)) := by
    rw [commute s _ b,commute s y b,commute s x b]
    exact subMul s b y x
  have sw (x y z : Vector) : EqV (mul s x (mul s y z)) (mul s y (mul s x z)) := by
    apply chain (rev (assoc _ _ _ _))
    rw [commute s x y]
    exact assoc _ _ _ _
  have l := sw y x x
  rw [commute s y x] at l
  have m := sw y x y
  apply chain (distributive _ _ _ _)
  apply chain (join (chain (e _) (subEq l (eq _))) (chain (distributive _ _ _ _)
    (join (chain (e _) (subEq m (eq _))) (e _))))
  exact chain (join (eq _) (sum _ _ _)) (sum _ _ _)

def denom (x : Vector) := diffV one x
def Safe (s : Int) (x : Vector) := norm s (denom x) ≠ 0
def inv (s : Int) (x : Vector) : Vector :=
  if h : norm s (denom x) ≠ 0 then quotient s (denom x) one h else zero

theorem inverse (hx : Safe s x) : EqV (mul s (denom x) (inv s x)) one := by
  unfold inv
  unfold Safe at hx
  rw [dif_pos hx]
  exact PlanarAlgebra.solution hx _

theorem diffD (x y : Vector) : EqV (diffV (denom x) (denom y)) (diffV y x) := by
  have n (a b : Value) : neg (add a (neg b))=add b (neg a) := by
    rw [sym b]
    unfold add AdjacentSplice.plus OrientedCut.neg
    congr 1
    rw [timesComm (-b.v),timesNeg,timesComm a.d,flipSum,Int.neg_neg,
      timesComm (-a.v),timesNeg,timesComm b.d]
  dsimp only [EqV,diffV,denom]
  rw [n,n]
  exact ⟨undo rfl _ _,undo rfl _ _⟩

theorem invSlope (hx : Safe s x) (hy : Safe s y) :
    EqV (mul s (diffV y x) (mul s (inv s x) (inv s y))) (diffV (inv s y) (inv s x)) := by
  have step {x : Vector} (h : Safe s x) (y : Vector) :
      EqV (mul s (mul s (inv s x) y) (denom x)) y := by
    rw [commute s _ (denom x)]
    exact chain (rev (assoc _ _ _ _)) (chain (scaleL s y (inverse h)) (identity _ _))
  rw [commute s (diffV y x)]
  apply chain (carry s _ (rev (diffD x y)))
  apply chain (subMul _ _ _ _)
  apply subEq (step hx _)
  rw [commute s (inv s x)]
  exact step hy _

#print axioms subEq
#print axioms subJoin
#print axioms cubeSlope
#print axioms inverse
#print axioms invSlope

def third : Vector := (PoleFixture.third,MovingWindow.atom 0)
def three : Vector := plus one (plus one one)
def H (s : Int) (x : Vector) := plus (mul s third (cube s x)) (mul s three (inv s x))
def f (s : Int) (x : Vector) := plus (mul s x x) (mul s three (mul s (inv s x) (inv s x)))
def S (s : Int) (x y : Vector) := plus (mul s third (sqSum s x y)) (mul s three (mul s (inv s x) (inv s y)))

theorem thirds (s : Int) : EqV (mul s third three) one := by
  change EqV (PlanarAlgebra.pack (1*3+s*0*0) (0*3+1*0) 3 (positive 2)) one
  rw [Int.mul_zero]
  exact ⟨rfl,rfl⟩

theorem diagS (s : Int) (x : Vector) : EqV (S s x x) (f s x) := by
  let u := mul s x x
  have e : EqV (mul s three u) (sqSum s x x) := by
    rw [commute]
    have p : EqV (mul s u one) u := by rw [commute];exact identity _ _
    exact chain (distributive _ _ _ _) (join p (chain (distributive _ _ _ _) (join p p)))
  apply join _ (eq _)
  exact chain (carry s third (rev e))
    (chain (rev (assoc _ _ _ _)) (chain (scaleL s u (thirds s)) (identity _ _)))

theorem secant (hx : Safe s x) (hy : Safe s y) :
    EqV (mul s (diffV y x) (S s x y)) (diffV (H s y) (H s x)) := by
  apply chain (distributive _ _ _ _)
  exact chain (join (keep third (cubeSlope s x y)) (keep three (invSlope hx hy))) (subJoin _ _ _ _)

#print axioms thirds
#print axioms diagS
#print axioms secant
end PlaneTaylor
