import CircleCompletion
import CircleAddress
set_option autoImplicit false
namespace CircleCartesian
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Late Cauchy Supply Family)
open CutHost (Point rat)
open WindowSlope (le area)
open MovingWindow (atom)
open CircleChart (X Y sq point nonneg scale0 trans inversePoint stock_pos)
open CircleCompletion (Valid Domain Snap)
open SimplePole (mag)
variable {A B T U : Point} {x y t r s u v : Value} {a b d k n : Int}


def err (a b d : Int) := (sq a+sq b)-sq d

theorem residual (p : 0<d) (h : 0≤a) (b : Int) :
    let t := inversePoint b p h
    a*mag t-X t*d=(d+a)*err a b d ∧ b*mag t-Y t*d=b*err a b d := by
  have e : err a b d = (b*b+(d+a)*(d+a)) - 2*(d*(d+a)) := by
    have f : (d+a)*(d+a)=d*d+a*a+(d*a+d*a) := by
      rw [distributeLeft,distribute,distribute,timesComm a d,comm (d*a) (a*a),shuffle]
    rw [f,show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul,distribute,shuffle (d*d) (d*a),
      ←asc (b*b),←subJoin' ]
    unfold err sq
    rw [comm (d*d) (a*a),←asc,comm (b*b),←subJoin']
  have g (m : Int) : (m*m-b*b) = 2*(m*m)-(b*b+m*m) := by
    rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul,←subJoin']
  dsimp only [inversePoint,X,Y,mag]
  rw [e,g,subTimes,timesSub,timesSub]
  have e' (a b c : Int) : a-(b-c)=(c+a)-b := by
    rw [Int.sub_eq_add_neg, diff,Int.sub_eq_add_neg, ←asc,comm a c]
    rfl
  rw [e',distributeLeft d a (b*b+_)]
  constructor <;> apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _
where
  subJoin' (x y z : Int) : x-y=x+z-(y+z) := by
    rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]


theorem valid_iff : Valid t ↔ 0≤t.v ∧ t.v≤t.d := by
  dsimp only [Valid,le,atom]
  rw [zeroTimes,timesComm t.v,Int.one_mul,Int.one_mul]

theorem projection_valid (h : Valid t) : Valid (point t).1 ∧ Valid (point t).2 := by
  obtain ⟨a,b⟩ := valid_iff.mp h
  have s : 0≤X t := by
    have e := orderJoin (tri (scale0 a b) (rightScale t.pos b)) (refl (-(t.v*t.v)))
    rw [inverse] at e
    exact e
  have u := CircleChart.unit t
  have m := weak (SimplePole.pos t)
  have g := orderJoin (refl (sq (X t))) (CircleChart.nn (Y t))
  have f := orderJoin (CircleChart.nn (X t)) (refl (sq (Y t)))
  rw [Int.add_zero] at g
  rw [comm 0,Int.add_zero] at f
  exact ⟨valid_iff.mpr ⟨s,CircleChart.sq_le m (u ▸ g)⟩,
    valid_iff.mpr ⟨nonneg (weak (positive 1)) (nonneg (weak t.pos) a),
      CircleChart.sq_le m (u ▸ f)⟩⟩

def Residual (k a b d : Int) :=
  k*err a b d < sq d ∧ k*(-err a b d) < sq d

theorem rational_control (p : 0<d) (h : 0≤a) (i : 0≤b) (j : b≤d)
    (e : Residual k a b d) :
    let t := inversePoint b p h
    Valid t ∧ MovingWindow.Near k (point t).1 ⟨a,d,p⟩ ∧
      MovingWindow.Near k (point t).2 ⟨b,d,p⟩ := by
  have s := stock_pos p h
  have l := orderJoin (refl d) h
  rw [Int.add_zero] at l
  have bound : (d+a)*sq d ≤ (b*b+(d+a)*(d+a))*d := by
    have f := orderJoin (CircleChart.nn b) (refl ((d+a)*(d+a)))
    rw [comm 0,Int.add_zero] at f
    apply tri _ (rightScale p f)
    rw [sq,←slide]
    exact rightScale p (scale s l)
  have small {v w : Int} (r : 0≤v) (z : v≤d+a) (g : k*w<sq d) :
      k*(v*w) < (b*b+(d+a)*(d+a))*d := by
    rw [switch k v]
    by_cases f : 0<v
    · exact tri (ltScale f g) (tri (rightScale (mulPos p p) z) bound)
    rw [anti (order f) r,zeroTimes]
    exact tri (mulPos s (mulPos p p)) bound
  have localize {v u w : Int} (r : 0≤v) (z : v≤d+a)
      (g : u*(b*b+(d+a)*(d+a))-w*d=v*err a b d) :
      MovingWindow.Near k ⟨w,mag (inversePoint b p h),SimplePole.pos _⟩ ⟨u,d,p⟩ := by
    dsimp only [MovingWindow.Near,RelationalTail.Sep,inversePoint,mag]
    rw [←diff (w*d),g,timesComm d,←timesNeg]
    exact ⟨fun f => noLt f (small r z e.1),fun f => noLt f (small r z e.2)⟩
  exact ⟨valid_iff.mpr ⟨i,tri j l⟩,localize (weak s) (refl _) (residual p h b).1,
    localize i (tri j l) (residual p h b).2⟩


def Unit (A B : Point) := ∀ k : Int, 0<k → ∃ a b d, ∃ p : 0<d,
  Snap k A ⟨a,d,p⟩ ∧ Snap k B ⟨b,d,p⟩ ∧ Residual k a b d

def Match (k : Int) (A B : Point) (t : Value) :=
  Valid t ∧ Snap k A (point t).1 ∧ Snap k B (point t).2

theorem adjust (h : Snap (2*k) A x) (v : Valid y) (e : MovingWindow.Near (2*k) y x) :
    Snap k A y := by
  obtain ⟨_,_,⟨u,g,a⟩,l,b,f⟩ := h
  exact ⟨v.1,v.2,⟨u,g,fun q => (RelationalTail.split q x).elim e.1 a⟩,
    l,b,fun q => (RelationalTail.split q x).elim f e.2⟩

theorem dense : Unit A B ↔ ∀ k : Int, 0<k → ∃ t, Match k A B t := by
  constructor
  · intro w k hk
    obtain ⟨a,b,d,p,x,y,h⟩ := w _ (mulPos (positive 1) hk)
    have ax := (valid_iff.mp (show Valid ⟨a,d,p⟩ from ⟨x.1,x.2.1⟩)).1
    have by' := valid_iff.mp (show Valid ⟨b,d,p⟩ from ⟨y.1,y.2.1⟩)
    obtain ⟨v,u,r⟩ := rational_control p ax by'.1 by'.2 h
    exact ⟨_,v,adjust x (projection_valid v).1 u,adjust y (projection_valid v).2 r⟩
  intro w k hk
  obtain ⟨t,_,h,g⟩ := w k hk
  refine ⟨X t,Y t,mag t,SimplePole.pos t,h,g,?_⟩
  rw [Residual,err,CircleChart.unit,diag,Int.neg_zero,Int.mul_zero]
  exact ⟨mulPos (SimplePole.pos t) (SimplePole.pos t),mulPos (SimplePole.pos t) (SimplePole.pos t)⟩

#print axioms residual
#print axioms valid_iff
#print axioms projection_valid
#print axioms rational_control
#print axioms adjust
#print axioms dense
end CircleCartesian
