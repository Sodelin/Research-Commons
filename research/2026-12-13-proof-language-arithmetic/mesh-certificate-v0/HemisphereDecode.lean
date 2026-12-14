import HemisphereReadout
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


open AdjacentSplice (Same)
private theorem wide (v : CircleCompletion.Valid x) : Sep 1 (atom (-1)) x := by
  change 1*x.d≤1*(x.v*1-(-1)*x.d)
  rw [Int.one_mul,Int.one_mul,timesComm x.v,Int.one_mul,timesComm (-1),timesNeg,
    timesComm x.d 1,Int.one_mul, Int.sub_eq_add_neg, Int.neg_neg]
  have g := orderJoin (CircleCartesian.valid_iff.mp v).1 (refl x.d)
  rw [comm 0,Int.add_zero] at g
  exact g

private theorem exact_chart (t : Value) :
    AdjacentSplice.Same (area (atom (-1)) (point t).1 t) (point t).2 := by
  change (X t*1-(-1)*mag t)*t.v * mag t = Y t*(mag t*1*t.d)
  have m : mag t+X t=t.d*t.d+t.d*t.d := by
    unfold mag X
    rw [Int.sub_eq_add_neg,comm (t.v*t.v),shuffle,inverse,Int.add_zero]
  rw [timesComm (X t),Int.one_mul,timesComm (-1),timesNeg,timesComm (mag t),Int.one_mul,
    Int.sub_eq_add_neg,Int.neg_neg,comm (X t),m,Y,show (2:Int)=1+1 from rfl,distributeLeft 1 1,
    Int.one_mul,distributeLeft,distributeLeft,distributeLeft]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _


def Ratio (k : Int) (A B : Point) (t : Value) :=
  Valid t ∧ ∃ x, CircleCompletion.Snap k A x ∧ Snap k B (area (atom (-1)) x t)

theorem probes (hk : 0<k) (h : Match k A B t) : Ratio k A B t :=
  ⟨h.1,_,h.2.1,recode hk h.2.2 (show Same (point t).2 _ from (exact_chart t).symm)⟩

theorem ratio_bound (hk : 0<k) (f : Ratio (demand k) A B t)
    (g : Ratio (demand k) A B u) : ¬Sep k t u := by
  intro bad
  obtain ⟨_,x,p,q⟩ := f
  obtain ⟨v,y,r,s⟩ := g
  have w := WidthCancel.propagate (wide ⟨p.1,p.2.1⟩) bad
  rw [Int.one_mul] at w
  have d : 0<2*k := mulPos (positive 1) hk
  rcases RelationalTail.split w (area (atom (-1)) y u) with e|e
  · exact nearer d q s e
  have h := RateMotion.right d v e
  rw [timesComm (2*k),Int.one_mul] at h
  exact h.elim (CircleCompletion.nearer d r p) (CircleCompletion.nearer d p r)

def inverseScale (k : Int) := demand (2*k)

theorem ratio_snap (hk : 0<k) (c : Readout A B T)
    (h : Ratio (inverseScale k) A B t) : Snap k T t := by
  have d : 0<2*k := mulPos (positive 1) hk
  obtain ⟨u,s,v⟩ := (readout.mp c).2 _ (demand_pos d)
  have j := probes (demand_pos d) v
  have l : 2*k≤demand (2*k) := by
    have g := rightScale d (show (1:Int)≤2 by decide)
    rw [Int.one_mul] at g
    exact tri g (scale (positive 1) g)
  exact adjust (trim d l s) h.1 ⟨ratio_bound d h j,ratio_bound d j h⟩

def quotient (x y : Value) (h : 0≤x.v) : Value :=
  ⟨x.d*y.v,(x.d+x.v)*y.d,mulPos (stock_pos x.pos h) y.pos⟩

theorem ratio (hk : 0<k) (h : CircleCompletion.Snap k A x) (g : Snap k B y) :
    Ratio k A B (quotient x y (CircleCartesian.valid_iff.mp (show CircleCompletion.Valid x from ⟨h.1,h.2.1⟩)).1) := by
  have a := (CircleCartesian.valid_iff.mp (show CircleCompletion.Valid x from ⟨h.1,h.2.1⟩)).1
  obtain ⟨l,r⟩ := valid_iff.mp (show Valid y from ⟨g.1,g.2.1⟩)
  have p := orderJoin (refl x.d) a
  rw [Int.add_zero] at p
  have w := rightScale y.pos p
  refine ⟨valid_iff.mpr ⟨?_,?_⟩,x,h,recode hk g ?_⟩
  · have u := scale x.pos l
    rw [timesNeg] at u
    exact tri (negOrder w) u
  · exact tri (scale x.pos r) w
  change y.v*(x.d*1*((x.d+x.v)*y.d))=(x.v*1-(-1)*x.d)*(x.d*y.v)*y.d
  rw [timesComm x.d 1,Int.one_mul,timesComm x.v 1,Int.one_mul,timesComm (-1),
    timesNeg,timesComm x.d 1,Int.one_mul,Int.sub_eq_add_neg,Int.neg_neg,comm x.v]
  apply anti <;> simp only [slide,switch,timesComm] <;> exact refl _

theorem recover (hk : 0<k) (c : Readout A B T)
    (h : CircleCompletion.Snap (inverseScale k) A x) (g : Snap (inverseScale k) B y) :
    Snap k T (quotient x y (CircleCartesian.valid_iff.mp (show CircleCompletion.Valid x from ⟨h.1,h.2.1⟩)).1) :=
  ratio_snap hk c (ratio (demand_pos (mulPos (positive 1) hk)) h g)


def front (x : Value) := if x.v<0 then atom 0 else x

theorem front_pos (x : Value) : 0≤(front x).v := by
  unfold front
  by_cases h : x.v<0
  · rw [if_pos h]; exact refl _
  rw [if_neg h]
  exact order h

theorem clamp_front (hk : 0<k) (a : CircleCompletion.Domain A) (h : Snap k A x) :
    CircleCompletion.Snap k A (front x) := by
  unfold front
  by_cases p : x.v<0
  · rw [if_pos p]
    have l : le x (atom 0) := by
      change x.v*1≤0*x.d
      rw [timesComm,Int.one_mul,zeroTimes];exact weak p
    have z : le (atom 0) (atom 1) := weak (positive 0)
    obtain ⟨u,v,w⟩ := h.2.2.1
    exact ⟨refl _,z,⟨u,v,fun g => w (CutMesh.left hk l g)⟩,
      CircleCompletion.down a.1 (CircleCompletion.fix hk (refl _) z).2.2.2⟩
  rw [if_neg p]
  refine ⟨?_,h.2⟩
  change 0*x.d≤x.v*1
  rw [zeroTimes,timesComm,Int.one_mul];exact order p

def decode (x y : Value) := quotient (front x) y (front_pos x)

theorem recover_signed (hk : 0<k) (c : Readout A B T)
    (h : Snap (inverseScale k) A x) (g : Snap (inverseScale k) B y) :
    Snap k T (decode x y) := by
  have a := (intrinsic.mp (coverage.mpr ⟨T,readout.mp c⟩)).1
  exact recover hk c (clamp_front (demand_pos (mulPos (positive 1) hk)) a h) g

theorem bidirectional :
    (CircleCompletion.Domain A ∧ Domain B ∧ Norm A B) ↔
    ∃ T, Readout A B T ∧
      (∀ k : Int, 0<k → ∀ x y, Snap (inverseScale k) A x → Snap (inverseScale k) B y →
        Snap k T (decode x y)) ∧
      ∀ U, Readout A B U → CutHost.Same T U := by
  constructor
  · intro h
    obtain ⟨T,c,u⟩ := full_range.mp h
    exact ⟨T,c,fun _ hk _ _ => recover_signed hk c,u⟩
  rintro ⟨T,c,_,u⟩
  exact full_range.mpr ⟨T,c,u⟩

#print axioms clamp_front
#print axioms decode
#print axioms recover_signed
#print axioms bidirectional
#print axioms probes
#print axioms ratio_bound
#print axioms ratio_snap
#print axioms ratio
#print axioms recover
end CircleSigned
