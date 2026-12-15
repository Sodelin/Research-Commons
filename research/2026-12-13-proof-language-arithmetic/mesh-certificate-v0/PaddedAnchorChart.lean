import DirectedWindowCalculus
import OneSidedTagObstruction
set_option autoImplicit false
namespace PaddedAnchorChart
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point rat)
open RealWindow (Span readings)
open RealGrid (Partition)
open ClosureTag (Inside)
open RelationalTail (Family Late)
open NamedGraph (Agree)
open OrdinaryFreeSeam (Integrates)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open MovingWindow (atom)
open BoundaryPrefixAnchor (Placement)
open DirectedWindowCalculus (Orientation directed increment)
open PiecewiseMesh (pair)
variable {a b c : Value} {G J : Graph} {X Y Z : Point}

def extend (a : Value) (G : Graph) : Graph := FreeSeam.glue a (OrdinaryDenseEdits.flat (atom 0)) G

theorem extends_integral (ca : lt c a) (g : Integrates G a b) : Integrates (extend a G) c b :=
  (OrdinaryFreeSeam.criterion ca (OrdinaryTag.supply.mp g.1).1).mpr
    ⟨OneSidedTagObstruction.flat_integrates ca _,g⟩

theorem part_extend (ca : le c a) {n : Int} {F : Family} (s : Partition G a b n X Y F) :
    Partition (extend a G) c b n X Y F := by
  induction s with
  | leaf d f t v =>
    refine .leaf d f t ?_
    intro p q l r hp hq hl hr
    obtain ⟨x,y,ax,xb,i,j,k,l',m⟩ := v p q l r hp hq hl hr
    exact ⟨x,y,Spike.Stack.transV ca ax,xb,.inr ⟨ax,i⟩,j,k,l',m⟩
  | join _ _ p q => exact .join p q

theorem span_extend (ca : le c a) (s : Span a b X Y) : Span c b X Y :=
  ⟨fun p h=>s.1 p (TubePatch.smaller h ca),s.2⟩

theorem read_extend (ca : le c a) {n : Nat} {v : Value}
    (s : Late (readings G a b X Y) n v) : Late (readings (extend a G) c b X Y) n v := by
  obtain ⟨i,e,F,p,q⟩ := s
  exact ⟨i,e,F,part_extend ca p,q⟩

theorem physical_agree (ca : lt c a) (g : Integrates G a b) (s : Span a b X Y) :
    Agree (readings G a b X Y) (readings (extend a G) c b X Y) := by
  have h := extends_integral ca g
  exact RepresentedEditFTC.matching (WindowRate.restriction g.1 g.2 s)
    (WindowRate.restriction h.1 h.2 (span_extend (weak ca) s)) (fun _ _=>read_extend (weak ca))

/-- Ambient left padding creates a single strictly earlier rational anchor
    for every original point, including the original left endpoint. -/
def lift_site (ca : lt c a) (x : Inside a b X) : Placement c b (rat c) X :=
  .earlier ⟨fun _ h=>h,CutHost.left.mpr (x.1 c ca),x.2⟩

def padded_increment (ca : lt c a) (x : Inside a b X) (y : Inside a b Y) :=
  increment (extend a G) (lift_site ca x) (lift_site ca y)

theorem strict (ca : lt c a) (g : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) (s : Span a b X Y) :
    Agree (padded_increment (G:=G) ca x y) (readings G a b X Y) := by
  have h := extends_integral ca g
  have t := span_extend (weak ca) s
  have e := physical_agree ca g s
  exact NamedGraph.trans (WindowRate.restriction h.1 h.2 t).1
    (DirectedWindowCalculus.reads h (lift_site ca x) (lift_site ca y) (.forward t)) ⟨e.2,e.1⟩

theorem directed_read (ca : lt c a) (g : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) (e : Orientation a b X Y) :
    Agree (padded_increment (G:=G) ca x y) (directed G e) := by
  cases e with
  | forward s => exact strict ca g x y s
  | equal s =>
    exact DirectedWindowCalculus.reads (extends_integral ca g) (lift_site ca x) (lift_site ca y) (.equal s)
  | backward s =>
    have h := extends_integral ca g
    have sw := span_extend (weak ca) s
    have t' := physical_agree ca g s
    have t := (show Agree (readings (extend a G) c b Y X) (readings G a b Y X) from ⟨t'.2,t'.1⟩)
    have m : Agree (OrientedCut.reverse (readings (extend a G) c b Y X))
        (OrientedCut.reverse (readings G a b Y X)) := by
      constructor <;> intro j hj
      · obtain ⟨n,e⟩ := t.2 j hj
        refine ⟨n,?_⟩
        intro x y h k p
        obtain ⟨u',hu,rfl⟩ := OrientedCut.late.mp h
        obtain ⟨v',hv,rfl⟩ := OrientedCut.late.mp k
        exact e v' u' hv hu (OrientedCut.reflected.mp p)
      · obtain ⟨n,e⟩ := t.1 j hj
        refine ⟨n,?_⟩
        intro x y h k p
        obtain ⟨u',hu,rfl⟩ := OrientedCut.late.mp h
        obtain ⟨v',hv,rfl⟩ := OrientedCut.late.mp k
        exact e v' u' hv hu (OrientedCut.reflected.mp p)
    exact NamedGraph.trans (OrientedCut.supply (WindowRate.restriction h.1 h.2 sw).1)
      (DirectedWindowCalculus.reads h (lift_site ca x) (lift_site ca y) (.backward sw)) m

theorem cocycle (ca : lt c a) (g : Integrates G a b)
    (x : Inside a b X) (y : Inside a b Y) (z : Inside a b Z) :
    Agree (pair (padded_increment (G:=G) ca x y) (padded_increment (G:=G) ca y z))
      (padded_increment (G:=G) ca x z) :=
  DirectedWindowCalculus.cocycle (extends_integral ca g) (lift_site ca x) (lift_site ca y) (lift_site ca z)

theorem canonical_exists (a : Value) : ∃ c, lt c a := by
  have h (x : Value) : ¬RelationalTail.Sep 1 x x :=
    fun bad=>noLt (refl _) (RelationalTail.pos (positive 0) bad)
  exact ⟨_,((GaugeBalls.interval (positive 0)).mpr ⟨h a,h a⟩).1⟩

#print axioms extends_integral
#print axioms physical_agree
#print axioms lift_site
#print axioms directed_read
#print axioms cocycle
#print axioms canonical_exists
end PaddedAnchorChart
