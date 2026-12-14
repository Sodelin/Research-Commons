import PoleNumerics
set_option autoImplicit false
namespace PoleAngle
open SimplePole (K mag eight loSum hiSum lower8 upper8 imag)
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV)
open PlaneTaylor (pt chain check check_iff)
open SegmentFTC (along)
open SegmentMesh (plus coord)
open AdjacentSplice (Same same_trans)
open PolygonMesh (Path Smooth Chords)
open MixedMesh (stage)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open StepMesh (Grid)
open MovingWindow (atom)
open EndpointMotion (add)
open WindowSlope (le)
open CutAudit (lt)
open GaugeLedger (unit telescope)
variable {c m n k : Int} {u w : Vector} {j : Nat}


open WindowSlope (area)
open AdjacentSplice (delta)
open RelationalTail (Sep)
variable {x y z l r : Value}
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _


private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone {z : Value} (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {z : Value} {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h


private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _



def d (x y : Value) := delta y x
def p (x y : Value) := x.d*y.d+x.v*y.v

theorem swap (x y : Value) : p x y=p y x := by
  unfold p; rw [timesComm,timesComm x.v]

theorem reverse (x y : Value) : d y x= -d x y := (diff _ _).symm

theorem wedge (x y z : Value) :
    d x y*p y z+d y z*p x y=d x z*mag y := by
  dsimp only [p,d,delta,mag]
  rw [subTimes,distribute,distribute,subTimes,distribute,distribute,subTimes,
    distribute,distribute]
  simp only [slide,timesComm,switch]
  have f (a b c h e g : Int) :
      (a+b-(c+h))+(e+h-(a+g))=b+e-(g+c) := by
    rw [subJoin,comm e h,shuffle,comm c h,shuffle h c,comm h a,comm c g,
      Int.sub_eq_add_neg,flipSum,shuffle,inverse,comm 0,Int.add_zero]
    rfl
  exact f _ _ _ _ _ _

theorem dot (x y z : Value) :
    p x y*p y z=p x z*mag y+d x y*d y z := by
  dsimp only [p,d,delta,mag]
  rw [distributeLeft,distribute,distribute,distributeLeft,distribute,distribute,
    subTimes,timesSub,timesSub]
  simp only [slide,timesComm,switch]
  have v (a b c : Int) : (a+b)+(c-a)=b+c := by
    rw [Int.sub_eq_add_neg,comm c,shuffle,inverse,comm 0,Int.add_zero]
  have f (a b c h e g : Int) :
      a+b+(c+h)=e+a+(h+g)+(b-e-(g-c)) := by
    rw [show b-e-(g-c)=b-e+ -(g-c) from rfl,diff,shuffle (e+a),v,comm h g,v,comm h c]
  exact f _ _ _ _ _ _

private theorem nn {a b : Int} (h : 0≤a) (g : 0≤b) : 0≤a*b := by
  by_cases q : 0<a
  · have t := scale q g; rw [Int.mul_zero] at t;exact t
  rw [anti (order q) h,zeroTimes]
  exact refl _

private theorem mono {a b c : Int} (h : 0≤a) (g : b≤c) : a*b≤a*c := by
  by_cases q : 0<a
  · exact scale q g
  rw [anti (order q) h,zeroTimes,zeroTimes]
  exact refl _

private theorem inc {a b : Int} (g : 0≤b) : a≤a+b := by
  have q := orderJoin (refl a) g
  rw [Int.add_zero] at q
  exact q

theorem dp (xy : le x y) : 0≤d x y := by
  have r := orderJoin xy (refl (-(x.v*y.d)))
  rw [inverse] at r
  exact r

theorem vp (ax : le (atom 0) x) : 0≤x.v := by
  change 0*x.d≤x.v*1 at ax
  rw [zeroTimes,timesComm,Int.one_mul] at ax
  exact ax

theorem pp (ax : le (atom 0) x) (xy : le x y) : 0<p x y :=
  tri (show 1≤x.d*y.d from mulPos x.pos y.pos) (inc (nn (vp ax) (vp (trans ax xy))))

def low (x y : Value) : Value := ⟨d x y*p x y,mag x*mag y,mulPos (SimplePole.pos x) (SimplePole.pos y)⟩
def high (ax : le (atom 0) x) (xy : le x y) : Value := ⟨d x y,p x y,pp ax xy⟩

theorem rise (ax : le (atom 0) x) (xy : le x y) (yz : le y z) :
    le (add (high ax xy) (high (trans ax xy) yz)) (high ax (trans xy yz)) := by
  dsimp only [le,add,AdjacentSplice.plus,high]
  rw [wedge,dot,slide,timesComm (mag y)]
  exact mono (dp (trans xy yz)) (inc (nn (dp xy) (dp yz)))

private theorem orderJoinNeg {a b : Int} (g : 0≤b) : a+ -b≤a := by
  have q := orderJoin (refl a) (negOrder g)
  rw [Int.neg_zero,Int.add_zero] at q
  exact q

theorem fall (xy : le x y) (yz : le y z) :
    le (low x z) (add (low x y) (low y z)) := by
  have a := dot x z y
  rw [swap z y,reverse y z,timesNeg] at a
  have b := dot y x z
  rw [swap y x,reverse x y,timesComm (-_),timesNeg] at b
  have e := mono (dp xy) (show p x z*p y z ≤ p x y*mag z from
    by rw [a];exact orderJoinNeg (nn (dp (trans xy yz)) (dp yz)))
  have f := mono (dp yz) (show p x y*p x z ≤ p y z*mag x from
    by rw [b];exact orderJoinNeg (nn (dp (trans xy yz)) (dp xy)))
  rw [timesComm (p x z),←slide] at e
  rw [←slide] at f
  have c := orderJoin e f
  rw [←distributeLeft,wedge] at c
  have g := scale (mulPos (mulPos (SimplePole.pos x) (SimplePole.pos y)) (SimplePole.pos z)) c
  dsimp only [le,add,AdjacentSplice.plus,low]
  simp only [distribute,distributeLeft,slide,switch,timesComm] at g ⊢
  exact g

theorem unitLaw (x y : Value) : mag x*mag y = p x y*p x y+d x y*d x y := by
  have a := dot x y x
  rw [swap y x,reverse x y,timesNeg] at a
  have e := congrArg (fun t => t+d x y*d x y) a
  dsimp only at e
  rw [asc,comm (-_),inverse,Int.add_zero,show p x x=mag x from comm _ _] at e
  exact e.symm

theorem order_cell (ax : le (atom 0) x) (xy : le x y) :
    le (area x y (K y).2) (high ax xy) ∧ le (low x y) (area x y (K x).2) := by
  have t := mono (vp (trans ax xy)) xy
  have e : p x y*y.d ≤ x.d*mag y := by
    have a := orderJoin t (refl (x.d*y.d*y.d))
    unfold p mag
    rw [distributeLeft,comm,distribute]
    simp only [slide,timesComm,switch] at a ⊢
    exact a
  have b := mono (dp xy) e
  have l := scale y.pos b
  have u := scale x.pos b
  change d x y*(y.d*y.d)*p x y≤d x y*(y.d*x.d*mag y) ∧
    d x y*p x y*(y.d*x.d*mag x)≤d x y*(x.d*x.d)*(mag x*mag y)
  have q := scale (SimplePole.pos x) u
  simp only [slide,timesComm,switch] at l q ⊢
  exact ⟨l,q⟩

theorem enclose (g : Grid k x y) (ax : le (atom 0) x) :
    le (loSum g) (eight (high ax (StepMesh.ordered g))) ∧
    le (eight (low x y)) (hiSum g) := by
  induction g with
  | leaf xy _ =>
    have q := order_cell ax xy
    exact ⟨SimplePole.eightLe q.1,SimplePole.eightLe q.2⟩
  | join g h i j =>
    have xy := StepMesh.ordered g
    have yz := StepMesh.ordered h
    obtain ⟨l,u⟩ := i ax
    obtain ⟨s,t⟩ := j (trans ax xy)
    have a := both l s
    have b := both u t
    rw [←SimplePole.eightAdd] at a b
    exact ⟨trans a (SimplePole.eightLe (rise ax xy yz)),
      trans (SimplePole.eightLe (fall xy yz)) b⟩

#print axioms wedge
#print axioms dot
#print axioms rise
#print axioms fall
#print axioms unitLaw
#print axioms order_cell
#print axioms enclose

inductive Chain : Value → Value → Value → Value → Prop where
  | leaf {x y a b} (ax : le (atom 0) x) (xy : le x y) :
      Same (eight (low x y)) a → Same (eight (high ax xy)) b → Chain x y a b
  | join {x y z a b c d} :
      Chain x y a b → Chain y z c d → Chain x z (add a c) (add b d)

theorem cross (s : Chain x y l r) (k : Int) :
    ∃ g : Grid k x y, le (loSum g) r ∧ le l (hiSum g) := by
  induction s with
  | leaf ax xy a b =>
    obtain ⟨g⟩ := StepMesh.supply xy k
    obtain ⟨u,v⟩ := enclose g ax
    exact ⟨g,trans u (asle b),trans (asle a.symm) v⟩
  | join _ _ i j =>
    obtain ⟨g,a,b⟩ := i
    obtain ⟨h,c,d⟩ := j
    exact ⟨.join g h,both a c,both b d⟩

theorem guard (s : Chain (atom 0) (atom 1) l r) :
    ¬Upper imag l ∧ ¬Lower imag r := by
  constructor
  · rintro ⟨k,hk,n,h⟩
    obtain ⟨g,_,v⟩ := cross s (8*(2*k))
    apply (SimplePole.bounds g).2
    refine ⟨2*k,mulPos (positive 1) hk,n,?_⟩
    intro x e
    exact (RelationalTail.split (CutMesh.right hk v (h _ e)) (loSum g)).resolve_right
      (SimplePole.narrow8 (mulPos (positive 1) hk) g)
  rintro ⟨k,hk,n,h⟩
  obtain ⟨g,u,_⟩ := cross s (8*(2*k))
  apply (SimplePole.bounds g).1
  refine ⟨2*k,mulPos (positive 1) hk,n,?_⟩
  intro x e
  exact (RelationalTail.split (CutMesh.left hk u (h _ e)) (hiSum g)).resolve_left
    (SimplePole.narrow8 (mulPos (positive 1) hk) g)

theorem sound (s : Chain (atom 0) (atom 1) l r) (a : lt x l) (b : lt r y) :
    Lower imag x ∧ Upper imag y := by
  obtain ⟨f,c⟩ := (PolygonChord.polygon _ SimplePole.ready (-1) false).1
  exact ⟨(RelationalTail.located f c a).resolve_right (guard s).1,
    (RelationalTail.located f c b).resolve_left (guard s).2⟩

#print axioms cross
#print axioms guard
#print axioms sound
end PoleAngle
