import VectorLinearReadout1030
import WindowPacket
import SpikeDirected
set_option autoImplicit false
namespace VectorDualReadout1035
open ModulusZone (Value)
open PlanarFTC (Vector Box)
open PlanarAlgebra (EqV)
open VectorRelationalLimit1025 (VectorFamily VLate VClose VSupply coordinate)
open VectorLinearReadout1030 (read dot)
open NamedGraph (Agree)
open AdjacentSplice (Same)
open SegmentMesh (coord)
open SignedOrderCore PairArithmetic
open MovingWindow (Near atom)
open EndpointMotion (add)
open RealLinear (mul)
open OrientedCut (neg)
variable {F G : VectorFamily} {p q l r : Vector}

def encode (p q x : Vector) : Vector := (dot p x,dot q x)
def coded (p q : Vector) (F : VectorFamily) : VectorFamily :=
  fun n y=>∃ x, F n x ∧ y=encode p q x

/-- Explicit two-row recovery is the metadata needed for a noncanonical
    pair of directions. No determinant normalization is required here. -/
def Dual (p q l r : Vector) :=
  ∀ x : Vector, EqV (encode l r (encode p q x)) x

private theorem axis (e : Dual p q l r) (x : Vector) (i : Bool) :
    Same (dot (if i then l else r) (encode p q x)) (coord i x) := by
  cases i
  · exact (e x).2
  · exact (e x).1

theorem encoded_agrees (hp : Agree (read p F) (read p G))
    (hq : Agree (read q F) (read q G)) : VClose (coded p q F) (coded p q G) := by
  apply VectorRelationalLimit1025.coordinate_iff.mpr
  intro i
  have transfer (v : Vector) (e : ∀ x, coord i (encode p q x)=dot v x)
      (h : Agree (read v F) (read v G)) :
      Agree (coordinate (coded p q F) i) (coordinate (coded p q G) i) := by
    constructor <;> intro k hk
    · obtain ⟨n,d⟩ := h.1 k hk
      refine ⟨n,?_⟩
      rintro _ _ ⟨j,nj,_,⟨x,hx,rfl⟩,rfl⟩ ⟨l,nl,_,⟨y,hy,rfl⟩,rfl⟩
      exact d _ _ ⟨j,nj,x,hx,e x⟩ ⟨l,nl,y,hy,e y⟩
    · obtain ⟨n,d⟩ := h.2 k hk
      refine ⟨n,?_⟩
      rintro _ _ ⟨l,nl,_,⟨y,hy,rfl⟩,rfl⟩ ⟨j,nj,_,⟨x,hx,rfl⟩,rfl⟩
      exact d _ _ ⟨l,nl,y,hy,e y⟩ ⟨j,nj,x,hx,e x⟩
  cases i
  · exact transfer q (fun _=>rfl) hq
  · exact transfer p (fun _=>rfl) hp

/-- Two readings suffice whenever an explicit dual recovers both
    coordinates, even though neither reading has to be a coordinate test. -/
theorem two_directions (e : Dual p q l r) :
    VClose F G ↔ Agree (read p F) (read p G) ∧ Agree (read q F) (read q G) := by
  refine ⟨fun h=>⟨VectorLinearReadout1030.transport p h,VectorLinearReadout1030.transport q h⟩,?_⟩
  intro ⟨hp,hq⟩
  have k := encoded_agrees hp hq
  apply VectorRelationalLimit1025.coordinate_iff.mpr
  intro i
  let v := if i then l else r
  have h := VectorLinearReadout1030.transport v k
  constructor <;> intro j hj
  · obtain ⟨n,f⟩ := h.1 j hj
    refine ⟨n,?_⟩
    rintro _ _ ⟨a,na,x,hx,rfl⟩ ⟨b,nb,y,hy,rfl⟩ sep
    exact f _ _ ⟨a,na,encode p q x,⟨x,hx,rfl⟩,rfl⟩ ⟨b,nb,encode p q y,⟨y,hy,rfl⟩,rfl⟩
      (GaugeReplay.carrySep (axis e y i).symm (axis e x i).symm sep)
  · obtain ⟨n,f⟩ := h.2 j hj
    refine ⟨n,?_⟩
    rintro _ _ ⟨b,nb,y,hy,rfl⟩ ⟨a,na,x,hx,rfl⟩ sep
    exact f _ _ ⟨b,nb,encode p q y,⟨y,hy,rfl⟩,rfl⟩ ⟨a,na,encode p q x,⟨x,hx,rfl⟩,rfl⟩
      (GaugeReplay.carrySep (axis e x i).symm (axis e y i).symm sep)

private theorem extV {p q : Value} (n : p.v=q.v) (d : p.d=q.d) : p=q := by
  cases p; cases q; dsimp only at n d; cases n; cases d; rfl

private theorem rightOne (n : Int) : n*1=n := (timesComm _ _).trans (Int.one_mul _)

private theorem mul_one (p : Value) : mul p (atom 1)=p :=
  extV (rightOne _) (rightOne _)

private theorem mul_zero (p : Value) : Same (mul p (atom 0)) (atom 0) := by
  dsimp [Same,mul,atom]
  rw [Int.mul_zero,zeroTimes,zeroTimes]

private theorem add_zero (p : Value) : add p (atom 0)=p := by
  apply extV
  · dsimp [add,AdjacentSplice.plus,atom]
    rw [rightOne,zeroTimes,Int.add_zero]
  · exact rightOne _

private theorem mul_neg (x a : Value) : mul x (neg a)=neg (mul x a) :=
  extV (timesNeg _ _) rfl

private theorem add_sym (u v : Value) : add u v=add v u := by
  apply extV
  · exact comm _ _
  · exact timesComm _ _

private theorem first_axis (x : Vector) : Same (dot (atom 1,atom 0) x) x.1 := by
  unfold dot
  dsimp only
  rw [mul_one]
  exact AdjacentSplice.same_trans (GaugeReplay.carryAdd rfl (mul_zero _)) (show Same _ _ from (add_zero x.1).symm ▸ rfl)

/-- For any rational shear, one axis and one tilted readout have an
    exact dual, obtained by reversing the shear. -/
theorem shear_dual (a : Value) :
    Dual (atom 1,atom 0) (a,atom 1) (atom 1,atom 0) (neg a,atom 1) := by
  intro x
  have first := first_axis x
  have left : Same (dot (atom 1,atom 0) (encode (atom 1,atom 0) (a,atom 1) x)) x.1 :=
    AdjacentSplice.same_trans (first_axis _) first
  constructor
  · exact left
  change Same (add (mul (dot (atom 1,atom 0) x) (neg a))
    (mul (dot (a,atom 1) x) (atom 1))) x.2
  rw [mul_one,mul_neg]
  have e : Same (mul (dot (atom 1,atom 0) x) a) (mul x.1 a) := CubicTiltFTC.prod first rfl
  apply AdjacentSplice.same_trans (GaugeReplay.carryAdd (WindowPacket.neg_same e) rfl)
  unfold dot
  dsimp only
  rw [mul_one,add_sym (neg (mul x.1 a))]
  exact Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel _ _

theorem shear_two_directions (a : Value) :
    VClose F G ↔ Agree (read (atom 1,atom 0) F) (read (atom 1,atom 0) G) ∧
      Agree (read (a,atom 1) F) (read (a,atom 1) G) :=
  two_directions (shear_dual a)

theorem all_direction_cuts (e : Dual p q l r) (sf : VSupply F) (sg : VSupply G)
    (h : Agree (read p F) (read p G) ∧ Agree (read q F) (read q G)) (v : Vector) (s : Value) :
    (RelationalTail.Lower (read v F) s ↔ RelationalTail.Lower (read v G) s) ∧
    (RelationalTail.Upper (read v F) s ↔ RelationalTail.Upper (read v G) s) :=
  VectorLinearReadout1030.cut_tests v ((two_directions e).mpr h) sf sg s

def fixed (x : Vector) : VectorFamily := fun _ y=>y=x
def origin : Vector := (atom 0,atom 0)

private theorem mul_swap (x y : Value) : mul x y=mul y x :=
  extV (timesComm _ _) (timesComm _ _)

private theorem zero_sum (a : Value) : Same (add (neg a) a) (atom 0) := by
  dsimp [Same,add,AdjacentSplice.plus,OrientedCut.neg,atom]
  have e : (-a.v)*a.d+a.v*a.d=0 := by
    rw [timesComm (-a.v),timesNeg,timesComm a.d,comm,inverse]
  rw [e,zeroTimes,zeroTimes]

private theorem perp_zero (p : Vector) : Same (dot p (neg p.2,p.1)) (atom 0) := by
  change Same (add (mul (neg p.2) p.1) (mul p.1 p.2)) (atom 0)
  rw [mul_swap (neg p.2) p.1,mul_neg]
  exact zero_sum _

private theorem origin_zero (p : Vector) : Same (dot p origin) (atom 0) := by
  have zp (b : Value) : Same (mul (atom 0) b) (atom 0) :=
    (mul_swap (atom 0) b).symm ▸ mul_zero b
  exact AdjacentSplice.same_trans (GaugeReplay.carryAdd (zp p.1) (zp p.2))
    (show Same (add (atom 0) (atom 0)) (atom 0) from rfl)

private theorem fixed_agrees {p x y : Vector} (e : Same (dot p x) (dot p y)) :
    Agree (read p (fixed x)) (read p (fixed y)) := by
  constructor <;> intro k hk
  · refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,_,rfl,rfl⟩ ⟨_,_,_,rfl,rfl⟩ bad
    exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep e.symm rfl bad))
  · refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,_,rfl,rfl⟩ ⟨_,_,_,rfl,rfl⟩ bad
    exact noLt (refl _) (RelationalTail.pos hk (GaugeReplay.carrySep e rfl bad))

private theorem separated_fixed {x y : Vector} (e : ¬EqV x y) :
    ¬VClose (fixed x) (fixed y) := by
  intro c
  apply e
  have one (i : Bool) : Same (coord i x) (coord i y) := by
    have probe (u v : Value) (h : CutAudit.lt u v) :
        RelationalTail.Sep (u.d*v.d) u v := by
      have q := scale (mulPos u.pos v.pos) (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp h)
      rw [timesComm _ 1,Int.one_mul] at q
      exact q
    have h := VectorRelationalLimit1025.relational c i
    apply anti
    · apply order
      intro bad
      obtain ⟨n,r⟩ := h.1 _ (mulPos (coord i y).pos (coord i x).pos)
      exact r _ _ ⟨n,Nat.le_refl _,x,rfl,rfl⟩ ⟨n,Nat.le_refl _,y,rfl,rfl⟩ (probe _ _ bad)
    · apply order
      intro bad
      obtain ⟨n,r⟩ := h.2 _ (mulPos (coord i x).pos (coord i y).pos)
      exact r _ _ ⟨n,Nat.le_refl _,y,rfl,rfl⟩ ⟨n,Nat.le_refl _,x,rfl,rfl⟩ (probe _ _ bad)
  exact ⟨one true,one false⟩

/-- Every nonzero rational direction has a nonzero invisible displacement.
    Thus a single directional readout cannot distinguish completed vectors. -/
theorem one_direction_insufficient (p : Vector) (h : ¬EqV p origin) :
    Agree (read p (fixed (neg p.2,p.1))) (read p (fixed origin)) ∧
      ¬VClose (fixed (neg p.2,p.1)) (fixed origin) := by
  refine ⟨fixed_agrees (AdjacentSplice.same_trans (perp_zero p) (origin_zero p).symm),?_⟩
  apply separated_fixed
  intro e
  apply h
  have f := WindowPacket.neg_same e.1
  rw [OrientedCut.involution] at f
  exact ⟨e.2,f⟩

#print axioms one_direction_insufficient
#print axioms all_direction_cuts
#print axioms shear_dual
#print axioms shear_two_directions
#print axioms encoded_agrees
#print axioms two_directions
end VectorDualReadout1035
