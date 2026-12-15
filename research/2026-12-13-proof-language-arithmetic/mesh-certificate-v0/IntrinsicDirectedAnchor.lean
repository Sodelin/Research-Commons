import PaddedAnchorChart
set_option autoImplicit false
namespace IntrinsicDirectedAnchor
open ModulusZone (Value)
open RationalDensity (Graph)
open ClosureTag (Inside)
open CutHost (Point rat)
open RealWindow (Span readings)
open RealGrid (Partition)
open RelationalTail (Family Late Supply Cauchy Below lower_cutoff)
open NamedGraph (Agree)
open AnchoredMean (Up)
open CalibrationCharacterization (Ready)
open OrdinaryFreeSeam (Integrates)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open DirectedWindowCalculus (Orientation directed increment)
open PaddedAnchorChart (span_extend lift_site)
variable {a b c d : Value} {G J K : Graph} {X Y : Point}

private theorem forbidden {F H : Family} (f : Supply F) (h : Supply H)
    (e : Below F H) (u : Up H F) : False := by
  obtain ⟨k,hk,n,p⟩ := u
  obtain ⟨m,q⟩ := e k hk
  obtain ⟨x,xl⟩ := f (n+m)
  obtain ⟨y,yl⟩ := h (n+m)
  exact q x y (lower_cutoff (Nat.le_add_left m n) xl)
    (lower_cutoff (Nat.le_add_left m n) yl)
    (p y x (lower_cutoff (Nat.le_add_right n m) yl) (lower_cutoff (Nat.le_add_right n m) xl))

/-- Compatibility in every supplied orientation gives compatibility without
    selecting any orientation, because strict output disagreement is refutable. -/
theorem orientation_eliminate {F H : Family} (f : Ready F) (h : Ready H)
    (x : Inside a b X) (y : Inside a b Y) (e : Orientation a b X Y → Agree F H) : Agree F H := by
  have neg (p : Orientation a b X Y → False) : False := by
    have xy : ¬CutHost.less X Y := fun s=>p (.forward ⟨x.1,s,y.2⟩)
    have yx : ¬CutHost.less Y X := fun s=>p (.backward ⟨y.1,s,x.2⟩)
    exact p (.equal (CutHost.tight xy yx))
  refine ⟨PositiveComparison.closed f.2 h.2 (fun up=>neg (fun s=>forbidden f.1 h.1 (e s).1 up)),
    PositiveComparison.closed h.2 f.2 (fun up=>neg (fun s=>forbidden h.1 f.1 (e s).2 up))⟩

def pad (a : Value) (J G : Graph) : Graph := FreeSeam.glue a J G

def delta (J G : Graph) (ca : lt c a) (x : Inside a b X) (y : Inside a b Y) :=
  increment (pad a J G) (lift_site ca x) (lift_site ca y)

private theorem orig_partition (ca : le c a) {n : Int} {F : Family}
    (s : Partition G a b n X Y F) : Partition (pad a J G) c b n X Y F := by
  induction s with
  | leaf d f t v =>
    refine .leaf d f t ?_
    intro p q l r hp hq hl hr
    obtain ⟨x,y,ax,xb,i,j,k,l',m⟩ := v p q l r hp hq hl hr
    exact ⟨x,y,Spike.Stack.transV ca ax,xb,.inr ⟨ax,i⟩,j,k,l',m⟩
  | join _ _ p q => exact .join p q

private theorem integrated (ca : lt c a) (j : Integrates J c a) (g : Integrates G a b) :
    Integrates (pad a J G) c b :=
  (OrdinaryFreeSeam.criterion ca (OrdinaryTag.supply.mp g.1).1).mpr ⟨j,g⟩

theorem original (ca : lt c a) (j : Integrates J c a) (g : Integrates G a b)
    (s : Span a b X Y) : Agree (readings G a b X Y) (readings (pad a J G) c b X Y) := by
  have h := integrated ca j g
  apply RepresentedEditFTC.matching (WindowRate.restriction g.1 g.2 s)
    (WindowRate.restriction h.1 h.2 (span_extend (weak ca) s))
  rintro n v ⟨i,t,F,p,q⟩
  exact ⟨i,t,F,orig_partition (weak ca) p,q⟩
  
private theorem mirror {F H : Family} (r : Agree F H) : Agree (OrientedCut.reverse F) (OrientedCut.reverse H) := by
  have h {U V : Family} (a : Below U V) : Below (OrientedCut.reverse V) (OrientedCut.reverse U) := by
    intro j hj
    obtain ⟨n,e⟩ := a j hj
    refine ⟨n,?_⟩
    intro x y h k p
    obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp h
    obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp k
    exact e v u hv hu (OrientedCut.reflected.mp p)
  exact ⟨h r.2,h r.1⟩

theorem ready (ca : lt c a) (j : Integrates J c a) (g : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) : Ready (delta J G ca x y) := by
  have h := integrated ca j g
  have u := BoundaryPrefixAnchor.start_ready h (lift_site ca x)
  have v := BoundaryPrefixAnchor.start_ready h (lift_site ca y)
  exact ⟨PrimitiveIncrement.supply v.1 u.1,PrimitiveIncrement.below v.2 u.2⟩

theorem oriented (ca : lt c a) (j : Integrates J c a) (g : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) (e : Orientation a b X Y) :
    Agree (delta J G ca x y) (directed G e) := by
  have h := integrated ca j g
  cases e with
  | equal z => exact DirectedWindowCalculus.reads h (lift_site ca x) (lift_site ca y) (.equal z)
  | forward s =>
    have v := original ca j g s
    have w := span_extend (weak ca) s
    exact NamedGraph.trans (WindowRate.restriction h.1 h.2 w).1
      (DirectedWindowCalculus.reads h (lift_site ca x) (lift_site ca y) (.forward w)) ⟨v.2,v.1⟩
  | backward s =>
    have v := original ca j g s
    have w := span_extend (weak ca) s
    exact NamedGraph.trans (OrientedCut.supply (WindowRate.restriction h.1 h.2 w).1)
      (DirectedWindowCalculus.reads h (lift_site ca x) (lift_site ca y) (.backward w))
      (mirror ⟨v.2,v.1⟩)

theorem pad_invariant (ca : lt c a) (da : lt d a) (j : Integrates J c a) (k : Integrates K d a)
    (g : Integrates G a b) (x : Inside a b X) (y : Inside a b Y) :
    Agree (delta J G ca x y) (delta K G da x y) := by
  apply orientation_eliminate (ready ca j g x y) (ready da k g x y) x y
  intro e
  have l := oriented ca j g x y e
  have r := oriented da k g x y e
  exact NamedGraph.trans (DirectedWindowCalculus.directed_ready g e).1 l ⟨r.2,r.1⟩

def anchor (a : Value) : Value := GaugeBalls.low a 1 (positive 0)

theorem anchor_left (a : Value) : lt (anchor a) a := by
  have h : ¬RelationalTail.Sep 1 a a :=
    fun bad=>noLt (refl _) (RelationalTail.pos (positive 0) bad)
  exact ((GaugeBalls.interval (positive 0)).mpr ⟨h,h⟩).1

def intrinsic (G : Graph) (x : Inside a b X) (y : Inside a b Y) : Family :=
  PaddedAnchorChart.padded_increment (G:=G) (anchor_left a) x y

theorem intrinsic_agree (ca : lt c a) (j : Integrates J c a) (g : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (delta J G ca x y) (intrinsic G x y) :=
  pad_invariant ca (anchor_left a) j (OneSidedTagObstruction.flat_integrates (anchor_left a) _) g x y

theorem intrinsic_cocycle {Z : Point} (g : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) (z : Inside a b Z) :
    Agree (PiecewiseMesh.pair (intrinsic G x y) (intrinsic G y z)) (intrinsic G x z) :=
  PaddedAnchorChart.cocycle (anchor_left a) g x y z

theorem intrinsic_reflection (g : Integrates G a b) (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic G y x) (OrientedCut.reverse (intrinsic G x y)) := by
  have h := PaddedAnchorChart.extends_integral (anchor_left a) g
  exact DirectedWindowCalculus.antisymmetric_names
    (BoundaryPrefixAnchor.start_ready h (lift_site (anchor_left a) x))
    (BoundaryPrefixAnchor.start_ready h (lift_site (anchor_left a) y))

#print axioms intrinsic_cocycle
#print axioms intrinsic_reflection
#print axioms orientation_eliminate
#print axioms original
#print axioms ready
#print axioms oriented
#print axioms pad_invariant
#print axioms anchor_left
#print axioms intrinsic_agree
end IntrinsicDirectedAnchor
