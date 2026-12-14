import CircleSigned
set_option autoImplicit false
namespace CircleSigned
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep Late Cauchy Supply Family)
open CutHost (Point rat)
open WindowSlope (le area)
open MovingWindow (atom)
open CircleChart (X Y sq point nonneg scale0 trans inversePoint stock_pos)
open CircleCompletion (Weak Up Down)
open SimplePole (mag)
variable {A B T U : Point} {x y t r s u v : Value} {a b d k n : Int}


open CircleCartesian (Residual residual err)
private theorem nt (x y : Int) : (-x)*y= -(x*y) := by rw [timesComm,timesNeg,timesComm]

theorem projection_valid (h : Valid t) : CircleCompletion.Valid (point t).1 ∧ Valid (point t).2 := by
  obtain ⟨a,b⟩ := valid_iff.mp h
  have s : 0≤X t := by
    have z := orderJoin (refl t.d) a
    rw [inverse] at z
    have w := orderJoin b (refl (-t.v))
    rw [inverse] at w
    have q := nonneg z w
    change 0≤(t.d+t.v)*(t.d-t.v) at q
    rw [timesSub,distributeLeft,distributeLeft,timesComm t.v t.d,comm (t.d*t.v) (t.v*t.v),
      Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero] at q
    exact q
  have u := CircleChart.unit t
  have m := weak (SimplePole.pos t)
  have g := orderJoin (refl (sq (X t))) (CircleChart.nn (Y t))
  have f := orderJoin (CircleChart.nn (X t)) (refl (sq (Y t)))
  rw [Int.add_zero] at g
  rw [comm 0,Int.add_zero] at f
  have r : sq (-(Y t)) ≤ sq (mag t) := by
    rw [←u]
    unfold sq
    rw [nt,timesNeg,Int.neg_neg]
    exact f
  have l := negOrder (CircleChart.sq_le m r)
  rw [Int.neg_neg] at l
  exact ⟨CircleCartesian.valid_iff.mpr ⟨s,CircleChart.sq_le m (u ▸ g)⟩,
    valid_iff.mpr ⟨l,CircleChart.sq_le m (u ▸ f)⟩⟩

theorem rational_control (p : 0<d) (h : 0≤a) (i : -d≤b) (j : b≤d)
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
  have both {v : Int} (r : -(d+a)≤v) (z : v≤d+a) :
      k*(v*err a b d) < (b*b+(d+a)*(d+a))*d ∧
      k*(v*(-err a b d)) < (b*b+(d+a)*(d+a))*d := by
    by_cases h : 0<v
    · exact ⟨small (weak h) z e.1,small (weak h) z e.2⟩
    have t := negOrder (order h)
    rw [Int.neg_zero] at t
    have q := negOrder r
    rw [Int.neg_neg] at q
    have g := small t q e.1
    have p := small t q e.2
    rw [nt,←timesNeg] at g
    rw [nt,timesNeg v,Int.neg_neg] at p
    exact ⟨p,g⟩
  have localize {v u w : Int} (r : -(d+a)≤v) (z : v≤d+a)
      (g : u*(b*b+(d+a)*(d+a))-w*d=v*err a b d) :
      MovingWindow.Near k ⟨w,mag (inversePoint b p h),SimplePole.pos _⟩ ⟨u,d,p⟩ := by
    dsimp only [MovingWindow.Near,RelationalTail.Sep,inversePoint,mag]
    rw [←diff (w*d),g,timesComm d,←timesNeg]
    exact ⟨fun f => noLt f (both r z).1,fun f => noLt f (both r z).2⟩
  have g := negOrder (weak s)
  rw [Int.neg_zero] at g
  exact ⟨valid_iff.mpr ⟨tri (negOrder l) i,tri j l⟩,localize (tri g (weak s)) (refl _) (residual p h b).1,
    localize (tri (negOrder l) i) (tri j l) (residual p h b).2⟩


def Unit (A B : Point) := ∀ k : Int, 0<k → ∃ a b d, ∃ p : 0<d,
  CircleCompletion.Snap k A ⟨a,d,p⟩ ∧ Snap k B ⟨b,d,p⟩ ∧ Residual k a b d

def Match (k : Int) (A B : Point) (t : Value) :=
  Valid t ∧ CircleCompletion.Snap k A (point t).1 ∧ Snap k B (point t).2

theorem adjust (h : Snap (2*k) A x) (v : Valid y) (e : MovingWindow.Near (2*k) y x) :
    Snap k A y := by
  obtain ⟨_,_,⟨u,g,a⟩,l,b,f⟩ := h
  exact ⟨v.1,v.2,⟨u,g,fun q => (RelationalTail.split q x).elim e.1 a⟩,
    l,b,fun q => (RelationalTail.split q x).elim f e.2⟩

theorem dense : Unit A B ↔ ∀ k : Int, 0<k → ∃ t, Match k A B t := by
  constructor
  · intro w k hk
    obtain ⟨a,b,d,p,x,y,h⟩ := w _ (mulPos (positive 1) hk)
    have ax := (CircleCartesian.valid_iff.mp (show CircleCompletion.Valid ⟨a,d,p⟩ from ⟨x.1,x.2.1⟩)).1
    have by' := valid_iff.mp (show Valid ⟨b,d,p⟩ from ⟨y.1,y.2.1⟩)
    obtain ⟨v,u,r⟩ := rational_control p ax by'.1 by'.2 h
    exact ⟨_,v,CircleCartesian.adjust x (projection_valid v).1 u,adjust y (projection_valid v).2 r⟩
  intro w k hk
  obtain ⟨t,_,h,g⟩ := w k hk
  refine ⟨X t,Y t,mag t,SimplePole.pos t,h,g,?_⟩
  rw [Residual,err,CircleChart.unit,diag,Int.neg_zero,Int.mul_zero]
  exact ⟨mulPos (SimplePole.pos t) (SimplePole.pos t),mulPos (SimplePole.pos t) (SimplePole.pos t)⟩


#print axioms projection_valid
#print axioms rational_control
#print axioms adjust
#print axioms dense
end CircleSigned
