import CircleChart
import PoleBrackets
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open SimplePole (mag pos K eight)
open WindowSlope (le area)
open AdjacentSplice (delta Same)
open MovingWindow (atom)
open PlanarFTC (Vector)

open SimplePole (twice)
open SignedOrderCore (refl)
variable {x y l u : Value}
private theorem nt (a b : Int) : (-a)*b= -(a*b) := by rw [timesComm,timesNeg,timesComm]
private theorem eight_eq (x : Value) : (eight x).v*x.d=8*x.v*(eight x).d := by
  have t (y : Value) : (twice y).v=2*y.v*y.d := by
    change y.v*y.d+y.v*y.d=_
    rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul,distributeLeft]
  have d (y : Value) : (twice y).d=y.d*y.d := rfl
  unfold eight
  rw [t,t,t,show (8:Int)=2*2*2 from rfl]
  simp only [d]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

def lengthNumerator (x y : Value) := 16*distNum x y
def geomean (x y l u : Value) :=
  l.v*u.v*distDen x y = lengthNumerator x y*(l.d*u.d)
def Low (x y : Value) := eight (area x y (K y).2)
def High (x y : Value) := eight (area x y (K x).2)
theorem exact_product (x y : Value) : geomean x y (Low x y) (High x y) := by
  let a := area x y (K y).2
  let b := area x y (K x).2
  have e : (8*a.v)*(8*b.v)*distDen x y=lengthNumerator x y*(a.d*b.d) := by
    unfold lengthNumerator distDen
    rw [chord]
    dsimp only [a,b,K,PlanarAlgebra.pack,area,sq]
    have c : (8:Int)*8=16*(2*2) := rfl
    rw [show (8:Int)=2*(2*2) from rfl,show (16:Int)=2*(2*(2*2)) from rfl]
    apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
  have g : (((eight a).v*a.d)*((eight b).v*b.d))*distDen x y=
      ((8*a.v*(eight a).d)*(8*b.v*(eight b).d))*distDen x y := by rw [eight_eq,eight_eq]
  have h : ((eight a).v*(eight b).v*distDen x y)*(a.d*b.d)=
      (8*a.v*(8*b.v)*distDen x y)*((eight a).d*(eight b).d) := by
    simp only [slide,switch,timesComm] at g ⊢
    exact g
  rw [e] at h
  have p := mulPos a.pos b.pos
  unfold geomean Low High
  change (eight a).v*(eight b).v*distDen x y=lengthNumerator x y*((eight a).d*(eight b).d)
  apply anti <;> apply unscale p <;> simp only [slide,switch,timesComm] at h ⊢ <;> rw [h] <;> exact refl _

private theorem nonneg {a b : Int} (e : 0≤a) (t : 0≤b) : 0≤a*b := by
  by_cases p : 0<a
  · have h := scale p t
    rw [Int.mul_zero] at h
    exact h
  rw [anti (order p) e,zeroTimes]
  exact refl _

theorem low_pos (e : le x y) : 0≤(Low x y).v := by
  have q := orderJoin e (refl (-(x.v*y.d)))
  rw [inverse] at q
  have t : 0≤(area x y (K y).2).v := nonneg q (weak (mulPos y.pos y.pos))
  have w {v : Value} (p : 0≤v.v) : 0≤(twice v).v := by
    have g := nonneg p (weak v.pos)
    have h := orderJoin g g
    rw [Int.add_zero] at h
    exact h
  exact w (w (w t))


def Band (x y l u : Value) :=
  0≤l.v ∧ le l u ∧
  sq l.v *distDen x y ≤ lengthNumerator x y*sq l.d ∧
  lengthNumerator x y*sq u.d ≤ sq u.v*distDen x y

private theorem scale0 {a b c : Int} (p : 0≤a) (e : b≤c) : a*b≤a*c := by
  by_cases t : 0<a
  · exact scale t e
  rw [anti (order t) p,zeroTimes,zeroTimes]
  exact refl _

theorem enclosure (p : 0≤l.v) (q : le l u) (h : geomean x y l u) : Band x y l u := by
  have m : 0≤u.v := by
    apply unscale l.pos
    rw [Int.mul_zero,timesComm]
    exact tri (nonneg p (weak u.pos)) q
  have t := mulPos (pos y) (pos x)
  have d : 0<distDen x y := mulPos t t
  refine ⟨p,q,?_,?_⟩
  · have f := scale d (scale0 p q)
    have j := congrArg (fun r => r*l.d) h
    dsimp only at j
    apply unscale u.pos
    unfold sq
    simp only [slide,switch,timesComm] at f j ⊢
    rw [←j]
    exact f
  have f := scale d (scale0 m q)
  have j := congrArg (fun r => r*u.d) h
  dsimp only at j
  apply unscale l.pos
  unfold sq
  simp only [slide,switch,timesComm] at f j ⊢
  rw [←j]
  exact f

open StepMesh (Grid)
open SimplePole (lower8 upper8 loSum hiSum)
open EndpointMotion (add)
variable {k : Int}
inductive Length : {x y : Value} → Grid k x y → Value → Value → Prop where
| leaf {x y l u} {xy : le x y} {e : ¬RelationalTail.Sep k x y} :
    Band x y l u → Length (Grid.leaf xy e) l u
| join {x y z} {g : Grid k x y} {h : Grid k y z} {l r t u} :
    Length g l r → Length h t u → Length (g.join h) (add l t) (add r u)

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


theorem lengths (ax : le (atom 0) x) (g : Grid k x y) : Length g (loSum g) (hiSum g) := by
  induction g with
  | leaf xy f => exact .leaf (enclosure (low_pos xy)
      (SimplePole.eightLe (SimplePole.cellBounds ax (.leaf xy f)).1) (exact_product _ _))
  | join g h r t => exact .join (r ax) (t (trans ax (StepMesh.ordered g)))

#print axioms enclosure
#print axioms lengths
#print axioms exact_product
#print axioms low_pos
end CircleChart
