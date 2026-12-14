import CircleClosedChange
import ChartDrift
set_option autoImplicit false
namespace ChartOrder
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open CutHost (Point less)
open RelationalTail (Sep)
open MovingWindow (atom)
open CircleSigned (Snap Valid)
open CircleChart (X Y point sq scale0 nonneg)
open SimplePole (mag)
open AdjacentSplice (delta)
open ChartChord (Site Seen SameSite)
open CircleCover (Axis)
open CircleTransition (world At global_snap)
variable {P Q R S : Site} {x y z t u v w : Value} {k n m : Int} {A B T U : Point}

def prod (x y : Value) : Value := ⟨x.v*y.v,x.d*y.d,mulPos x.pos y.pos⟩
def Cross (k : Int) (x y u v : Value) := Sep k (prod y u) (prod x v)
def precision (k : Int) := 2*(2*(2*(2*k)))
theorem prec (hk : 0<k) : 0<precision k :=
  mulPos (positive 1) (mulPos (positive 1) (mulPos (positive 1) (mulPos (positive 1) hk)))

def Positive (P Q : Site) :=
  ∃ k : Int, 0<k ∧ ∃ x y u v,
  Snap (precision k) P.x x ∧ Snap (precision k) P.y y ∧
  Snap (precision k) Q.x u ∧ Snap (precision k) Q.y v ∧ Cross k x y u v

private theorem asArea (x y : Value) : CircleCartesian.times x y=prod x y := by
  dsimp only [CircleCartesian.times,WindowSlope.area,delta,atom,prod]
  congr 1
  · rw [timesComm x.v,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  rw [timesComm x.d,Int.one_mul]
private theorem symm (x y : Value) : prod x y=prod y x := by
  unfold prod
  congr 1 <;> exact timesComm _ _

theorem perturb (hk : 0<k) (a : Snap (2*(2*k)) A x) (b : Snap (2*(2*k)) A u)
    (c : Snap (2*(2*k)) B y) (d : Snap (2*(2*k)) B v) : ¬Sep k (prod x y) (prod u v) := by
  have r : 0<2*k := mulPos (positive 1) hk
  have one {X : Point} {p q t : Value} (e : Snap (2*(2*k)) X p) (f : Snap (2*(2*k)) X q)
      (l : Valid t) : ¬Sep (2*k) (prod p t) (prod q t) := by
    intro g
    rw [←asArea,←asArea] at g
    have h := RateMotion.right r (M:=1) l g
    rw [timesComm (2*k),Int.one_mul] at h
    exact h.elim (CircleSigned.nearer r e f) (CircleSigned.nearer r f e)
  intro h
  have g := (RelationalTail.split h (prod u y)).resolve_left (one a b ⟨c.1,c.2.1⟩)
  rw [symm u y,symm u v] at g
  exact one c d ⟨b.1,b.2.1⟩ g

theorem replay (e : Positive P Q) :
    ∃ k : Int, 0<k ∧ ∀ x y u v, Snap (precision k) P.x x → Snap (precision k) P.y y →
    Snap (precision k) Q.x u → Snap (precision k) Q.y v → Cross (2*(2*k)) x y u v := by
  obtain ⟨k,h,x,y,u,v,a,b,c,d,j⟩ := e
  refine ⟨k,h,?_⟩
  intro x' y' u' v' p q r s
  have t : 0<2*k := mulPos (positive 1) h
  have l : 2*(2*(2*k)) ≤ precision k := by
    have m := scale t (show (1:Int)≤2 by decide)
    rw [timesComm _ 1,Int.one_mul,timesComm _ 2] at m
    exact scale (positive 1) (scale (positive 1) m)
  have b' := mulPos (positive 1) (mulPos (positive 1) t)
  have f := (RelationalTail.split j (prod y' u')).resolve_left (perturb t
    (CircleSigned.trim b' l b) (CircleSigned.trim b' l q)
    (CircleSigned.trim b' l c) (CircleSigned.trim b' l r))
  exact (RelationalTail.split f (prod x' v')).resolve_right (perturb
    (mulPos (positive 1) t) p a s d)

theorem recode (a : SameSite P R) (b : SameSite Q S) (e : Positive P Q) : Positive R S := by
  obtain ⟨k,h,x,y,u,v,f,g,r,t,j⟩ := e
  exact ⟨k,h,x,y,u,v,ChartChord.copy a.1 f,ChartChord.copy a.2 g,
    ChartChord.copy b.1 r,ChartChord.copy b.2 t,j⟩

def factor (t u : Value) := t.d*u.d+t.v*u.v
theorem identity (t u : Value) :
    X t*Y u-Y t*X u = 2*(delta u t*factor t u) := by
  have f (a b c d : Int) : a-b-(c-d)=a+d-(c+b) := by
    rw [Int.sub_eq_add_neg,diff,Int.sub_eq_add_neg,Int.sub_eq_add_neg,
        Int.sub_eq_add_neg,flipSum,asc,asc,comm (-b),asc]
  unfold X Y delta factor
  rw [timesComm _ (2*_),slide 2,slide 2,←timesSub,timesSub (u.d*u.v),timesSub (t.d*t.v),subTimes,distribute,distribute,f]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

def Sign (k : Int) (t u : Value) :=
  mag t*mag u ≤ k*(2*(delta u t*factor t u))

private theorem cross_raw {a b c d r s : Int} {p : 0<r} {q : 0<s} :
    Cross k ⟨a,r,p⟩ ⟨b,r,p⟩ ⟨c,s,q⟩ ⟨d,s,q⟩ ↔ r*s ≤ k*(a*d-b*c) := by
  dsimp only [Cross,RelationalTail.Sep,prod]
  rw [←subTimes,←slide k,timesComm (k*_) (r*s)]
  exact ⟨fun f => unscale (mulPos p q) f,fun f => scale (mulPos p q) f⟩

theorem chart (i : Axis) (t u : Value) :
    Cross k (world t i).1 (world t i).2 (world u i).1 (world u i).2 ↔ Sign k t u := by
  have w (a b c d : Int) : (-b)*c-a*(-d)=a*d-b*c := by
    rw [timesComm (-b),timesNeg c,timesComm c,timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm];rfl
  have q (a b c d : Int) : a*(-d)-(-b)*c=b*c-a*d := by
    rw [timesComm (-b),timesNeg c,timesComm c,timesNeg,Int.sub_eq_add_neg,Int.neg_neg,comm];rfl
  have g (a b : Int) : (-a)*(-b)=a*b := by
    rw [timesNeg,timesComm,timesNeg,Int.neg_neg,timesComm]
  cases i <;> dsimp only [world,CircleTransition.undo,CircleCover.forward,CircleCover.cross,
      point,PlanarAlgebra.pack,OrientedCut.neg]
  · exact cross_raw.trans (by rw [identity];exact Iff.rfl)
  · exact cross_raw.trans (by rw [w,identity];exact Iff.rfl)
  · exact cross_raw.trans (by rw [g,g,identity];exact Iff.rfl)
  · exact cross_raw.trans (by rw [q,identity];exact Iff.rfl)

#print axioms perturb
#print axioms replay
#print axioms recode
#print axioms identity
#print axioms chart
end ChartOrder
