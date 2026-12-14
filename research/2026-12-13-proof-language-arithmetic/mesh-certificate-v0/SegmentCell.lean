import PlanarAlgebra
import RealLinear
set_option autoImplicit false
namespace SegmentFTC
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector Plane)
open PlanarAlgebra (EqV mul pack A B D R I)
open AdjacentSplice (Same same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open WindowSlope (area le)
open GaugeReplay (carryAdd carryArea)
open RelationalTail (Family Sep Lower Upper)
open MovingWindow (Near atom)
open RationalDensity (Graph Dense Uniform values)
open NamedContinuity (Center)
open GaugeBar (Bar)
open CutAudit (lt)
variable {x y a b z w t : Value} {s k m : Int} {p v h : Vector}

-- The accumulated differential on the oriented affine path p+t*v.
def along (p v : Vector) (t : Value) : Vector :=
  (add (RealLinear.mul t v.1) p.1,add (RealLinear.mul t v.2) p.2)
def diffV (u w : Vector) : Vector :=
  (add u.1 (neg w.1),add u.2 (neg w.2))
def weight (x y : Value) (h : Vector) : Vector := (area x y h.1,area x y h.2)
def linear (c d : Value) (u : Vector) : Value :=
  add (RealLinear.mul u.1 c) (RealLinear.mul u.2 d)

theorem coordinates (s : Int) (h v : Vector) :
    EqV (PlanarAlgebra.mul s h v)
      (linear v.1 (RealLinear.mul (atom s) v.2) h,linear v.2 v.1 h) := by
  dsimp only [EqV,Same,PlanarAlgebra.mul,PlanarAlgebra.pack,R,I,A,B,D,linear,RealLinear.mul,
    atom,add,AdjacentSplice.plus]
  constructor
  · rw [Int.one_mul]
    apply anti <;> simp only [distributeLeft,slide,switch,timesComm] <;> exact refl _
  rw [comm]
  apply anti <;> simp only [distributeLeft,slide,switch,timesComm] <;> exact refl _

private theorem sameMul (e : Same x y) (f : Same z w) :
    Same (RealLinear.mul x z) (RealLinear.mul y w) := by
  have g : (x.v*y.d)*(z.v*w.d)=(y.v*x.d)*(w.v*z.d) := by
    rw [show x.v*y.d=y.v*x.d from e,show z.v*w.d=w.v*z.d from f]
  dsimp only [Same,RealLinear.mul]
  simp only [slide,switch,timesComm] at g ⊢
  exact g

theorem carry (s : Int) (h : Vector) {u v : Vector} (e : EqV u v) :
    EqV (PlanarAlgebra.mul s h u) (PlanarAlgebra.mul s h v) := by
  have p := coordinates s h u
  have q := coordinates s h v
  exact ⟨same_trans p.1 (same_trans (carryAdd (sameMul rfl e.1)
    (sameMul rfl (sameMul rfl e.2))) q.1.symm),
    same_trans p.2 (same_trans (carryAdd (sameMul rfl e.2) (sameMul rfl e.1)) q.2.symm)⟩

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩
  

private theorem shift (x y z : Value) :
    Same (add (add y z) (neg (add x z))) (add y (neg x)) := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [Same,add,AdjacentSplice.plus,OrientedCut.neg]
  have nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]
  rw [nt,nt,←Int.sub_eq_add_neg,←Int.sub_eq_add_neg,distributeLeft,distributeLeft,
    mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,e,←subTimes]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

theorem displacement (p v : Vector) (x y : Value) :
    EqV (diffV (along p v y) (along p v x)) (weight x y v) :=
  ⟨same_trans (shift _ _ _) (RealLinear.slope _ _ _).symm,
    same_trans (shift _ _ _) (RealLinear.slope _ _ _).symm⟩

theorem homogeneous (s : Int) (h v : Vector) (x y : Value) :
    EqV (PlanarAlgebra.mul s h (weight x y v)) (weight x y (PlanarAlgebra.mul s h v)) := by
  dsimp only [EqV,Same,PlanarAlgebra.mul,PlanarAlgebra.pack,R,I,A,B,D,weight,area]
  constructor <;> apply anti <;>
    simp only [distribute,distributeLeft,slide,switch,timesComm] <;> exact refl _

theorem cell (s : Int) (p v h : Vector) (x y : Value) :
    EqV (PlanarAlgebra.mul s h (diffV (along p v y) (along p v x)))
      (weight x y (PlanarAlgebra.mul s h v)) := by
  have u := carry s h (displacement p v x y)
  have w := homogeneous s h v x y
  exact ⟨same_trans u.1 w.1,same_trans u.2 w.2⟩

#print axioms coordinates
#print axioms carry
#print axioms displacement
#print axioms homogeneous
#print axioms cell
end SegmentFTC
