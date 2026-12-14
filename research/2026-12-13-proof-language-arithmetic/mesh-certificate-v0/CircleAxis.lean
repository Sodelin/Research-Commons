import CircleCover
import CircleSigned
set_option autoImplicit false
namespace CircleCover
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Sep)
open CutHost (Point rat)
open CircleCompletion (Weak Up Down)
open MovingWindow (atom)
open OrientedCut (neg involution)
open CutAudit (lt)
open WindowSlope (le)
open CircleSigned (Snap Domain Norm)
open CircleChart (sq)
open CircleCartesian (norm times)
variable {A B : Point} {x y z : Value} {k n a b d : Int}

private theorem neg_mult (a b : Int) : (-a)*b= -(a*b) := by
  rw [timesComm,timesNeg,timesComm]

private theorem within (hd : 0<d) (e : 2*a≤d) (f : 2*(-a)≤d) :
    4*sq a≤sq d := by
  have g : sq (2*a)≤sq d := by
    by_cases t : 0<2*a
    · exact tri (scale t e) (rightScale hd e)
    have m := negOrder (order t)
    rw [Int.neg_zero] at m
    rw [timesNeg] at f
    have q := tri (CircleChart.scale0 m f) (rightScale hd f)
    rw [neg_mult,timesNeg,Int.neg_neg] at q
    exact q
  rw [sq,slide,switch a,←slide 2 2] at g
  exact g

def Small (x : Value) := 2*x.v≤x.d ∧ 2*(-x.v)≤x.d

theorem outside (h : MovingWindow.Near 2 (norm x y) (atom 1)) (w : Small x) (v : Small y) :
    False := by
  have t := (CircleCartesian.clear h).2
  have r (x y : Value) (g : Small x) :
      4*sq (x.v*y.d) ≤ sq (x.d*y.d) := by
    apply within (mulPos x.pos y.pos)
    · rw [←slide];exact rightScale y.pos g.1
    rw [←neg_mult,←slide]
    exact rightScale y.pos g.2
  have l := r y x v
  rw [timesComm y.d x.d] at l
  have z := orderJoin (r x y w) l
  rw [←distribute] at z
  have f (a b : Int) (p : 4*a≤b+b) : b≤2*(b-a) := by
    have q : 2*a≤b := by
      apply unscale (show (0:Int)<2 from positive 1)
      rw [←slide,show (2:Int)*2=4 from rfl]
      rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
      exact p
    rw [timesSub]
    have t := orderJoin (refl b) (negOrder q)
    rw [inverse] at t
    have c := orderJoin (refl b) t
    rw [Int.add_zero,←asc] at c
    rw [show 2*b=b+b from by rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]]
    exact c
  unfold CircleCartesian.err at t
  rw [diff] at t
  exact noLt (f _ _ z) t

inductive Axis where
  | east | north | west | south
  deriving Repr

def axis (x y : Value) : Axis :=
  if x.d<2*x.v then .east
  else if x.d<2*(-x.v) then .west
  else if y.d<2*y.v then .north
  else .south

def front (A B : Point) : Axis → Point
  | .east => A
  | .north => B
  | .west => reflect A
  | .south => reflect B

def lateral (A B : Point) : Axis → Point
  | .east => B
  | .north => reflect A
  | .west => reflect B
  | .south => A

def Open (A : Point) := A.L (eighths 3)

theorem open_of (h : Observe 8 A x) (e : x.d<2*x.v) : Open A := by
  have f : le ⟨1,2,positive 1⟩ x := by
    change 1*x.d≤x.v*2
    rw [Int.one_mul,timesComm]; exact weak e
  exact certify h.2 (CutMesh.right (positive 7) f
    (show Sep 8 (eighths 3) ⟨1,2,positive 1⟩ by unfold RelationalTail.Sep;decide))

theorem select (h : MovingWindow.Near 2 (norm x y) (atom 1)) (a : Observe 8 A x)
    (b : Observe 8 B y) : Open (front A B (axis x y)) := by
  unfold axis
  by_cases e : x.d<2*x.v
  · rw [if_pos e];exact open_of a e
  rw [if_neg e]
  by_cases f : x.d<2*(-x.v)
  · rw [if_pos f];exact open_of (reverse_observation a) f
  rw [if_neg f]
  by_cases g : y.d<2*y.v
  · rw [if_pos g];exact open_of b g
  rw [if_neg g]
  by_cases t : y.d<2*(-y.v)
  · exact open_of (reverse_observation b) t
  exact False.elim (outside h ⟨order e,order f⟩ ⟨order g,order t⟩)

theorem margin (o : Open A) (r : 8≤n) (h : Observe n A x) :
    lt (eighths 2) x ∧ 10*x.d<8*(x.d+x.v) := by
  have t := robust o (show Sep 8 (eighths 2) (eighths 3) by unfold RelationalTail.Sep;decide) r h.1
  exact ⟨t,denominator t⟩

#print axioms outside
#print axioms open_of
#print axioms select
#print axioms margin

private theorem reverse_lt (h : lt x y) : lt (neg y) (neg x) := by
  dsimp only [lt,OrientedCut.neg]
  rw [timesComm (-y.v),timesComm (-x.v),timesNeg,timesNeg,timesComm x.d,timesComm y.d]
  apply (gap _ _).mpr
  rw [Int.sub_eq_add_neg,Int.neg_neg,comm]
  exact (gap _ _).mp h

theorem reflect_domain (h : Domain A) : Domain (reflect A) := by
  constructor
  · constructor
    · intro t f
      exact h.2.2 (neg t) (reverse_lt (x:=t) (y:=atom (-1)) f)
    intro t f
    have a := reverse_lt (x:=neg t) (y:=atom 1) (h.2.1 _ f)
    rw [involution] at a
    exact a
  constructor
  · intro t f
    have a := reverse_lt (x:=atom (-1)) (y:=neg t) (h.1.2 _ f)
    rw [involution] at a
    exact a
  intro t f
  exact h.1.1 (neg t) (reverse_lt (x:=atom 1) (y:=t) f)

theorem positive_domain (h : Domain A) (o : Open A) : CircleCompletion.Domain A := by
  have a := CutAudit.down A.core (show CutAudit.le (atom 0) (eighths 3) by
    unfold CutAudit.le; decide) o
  exact ⟨⟨fun _ f => CutAudit.down A.core (weak f) a,fun _ f => CutAudit.separated A.core a f⟩,h.2⟩

theorem pullback (e : Snap k (reflect A) x) : Snap k A (neg x) := by
  have t := CircleSigned.valid_iff.mp (show CircleSigned.Valid x from ⟨e.1,e.2.1⟩)
  have a := negOrder t.1
  rw [Int.neg_neg] at a
  have b := (CircleSigned.valid_iff (t:=neg x)).mpr ⟨negOrder t.2,a⟩
  exact ⟨b.1,b.2,recover e.2.2⟩

open WindowSlope (area)
private theorem prod (x y : Value) :
    times x y=⟨x.v*y.v,x.d*y.d,mulPos x.pos y.pos⟩ := by
  dsimp only [CircleCartesian.times,area,AdjacentSplice.delta,atom]
  congr 1
  · rw [timesComm x.v,Int.one_mul,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  rw [timesComm x.d,Int.one_mul]

private theorem sqneg (x : Value) : times (neg x) (neg x)=times x x := by
  rw [prod,prod]
  dsimp only [OrientedCut.neg]
  rw [neg_mult,timesNeg,Int.neg_neg]

theorem norm_shift (h : Norm A B) : Norm B (reflect A) := by
  intro k hk
  obtain ⟨n,p,r⟩ := h _ hk
  refine ⟨n,p,?_⟩
  intro x y f g
  have q := r _ _ (pullback g) f
  rw [norm,sqneg,CircleChart.sym] at q
  exact q

theorem invariant (h : Norm A B) (i : Axis) : Norm (front A B i) (lateral A B i) := by
  have w : Norm (reflect A) (reflect B) := norm_shift (norm_shift h)
  cases i
  · exact h
  · exact norm_shift h
  · exact w
  intro k hk
  obtain ⟨n,p,r⟩ := h _ hk
  refine ⟨n,p,?_⟩
  intro x y f g
  have q := r _ _ g (pullback f)
  rw [norm,sqneg,CircleChart.sym] at q
  exact q

def Safe (A B : Point) (i : Axis) := Open (front A B i) ∧
  CircleCompletion.Domain (front A B i) ∧ Domain (lateral A B i) ∧ Norm (front A B i) (lateral A B i)

theorem safe_of (a : Domain A) (b : Domain B) (h : Norm A B) (i : Axis)
    (o : Open (front A B i)) : Safe A B i := by
  refine ⟨o,positive_domain ?_ o,?_,invariant h i⟩
  · cases i
    · exact a
    · exact b
    · exact reflect_domain a
    · exact reflect_domain b
  cases i
  · exact b
  · exact reflect_domain a
  · exact reflect_domain b
  · exact a

#print axioms reflect_domain
#print axioms positive_domain
#print axioms pullback
#print axioms norm_shift
#print axioms invariant
#print axioms safe_of
end CircleCover
