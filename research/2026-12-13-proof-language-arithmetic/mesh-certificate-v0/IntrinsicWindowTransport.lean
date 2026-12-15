import IntrinsicDirectedAnchor
set_option autoImplicit false
namespace IntrinsicWindowTransport
open ModulusZone (Value)
open RationalDensity (Graph)
open ClosureTag (Inside)
open CutHost (Point rat)
open RealWindow (Span readings)
open RealGrid (Partition)
open RelationalTail (Family Late)
open NamedGraph (Agree)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open DirectedWindowCalculus (Orientation directed)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
variable {a b c d e f u v : Value} {G H : Graph} {X Y : Point}

def Inclusion (G H : Graph) (a b : Value) :=
  ∀ x v, le a x → le x b → G x v → H x v

theorem span_grow (ca : le c a) (bd : le b d) (s : Span a b X Y) : Span c d X Y :=
  ⟨(fun p h=>s.1 p (TubePatch.smaller h ca)),s.2.1,fun p h=>s.2.2 p (TubePatch.larger bd h)⟩

theorem inside_grow (ca : le c a) (bd : le b d) (s : Inside a b X) : Inside c d X :=
  ⟨(fun p h=>s.1 p (TubePatch.smaller h ca)),fun p h=>s.2 p (TubePatch.larger bd h)⟩

theorem partition_grow (ca : le c a) (bd : le b d) (i : Inclusion G H a b)
    {k : Int} {F : Family} (s : Partition G a b k X Y F) : Partition H c d k X Y F := by
  induction s with
  | leaf h k t p =>
    refine .leaf h k t ?_
    intro l u r v ll uu rr vv
    obtain ⟨x,z,ax,xb,g,p,q,r,s⟩ := p l u r v ll uu rr vv
    exact ⟨x,z,Spike.Stack.transV ca ax,Spike.Stack.transV xb bd,i x z ax xb g,p,q,r,s⟩
  | join _ _ p q => exact .join p q

theorem integral_grow (ca : le c a) (bd : le b d) (i : Inclusion G H a b)
    (g : Integrates G a b) (h : Integrates H c d) (s : Span a b X Y) :
    Agree (readings G a b X Y) (readings H c d X Y) := by
  apply RepresentedEditFTC.matching (WindowRate.restriction g.1 g.2 s)
    (WindowRate.restriction h.1 h.2 (span_grow ca bd s))
  rintro n v ⟨j,nj,F,w,p⟩
  exact ⟨j,nj,F,partition_grow ca bd i w,p⟩

private theorem ready (g : Integrates G a b) (x : Inside a b X) (y : Inside a b Y) :
    CalibrationCharacterization.Ready (intrinsic G x y) :=
  IntrinsicDirectedAnchor.ready (anchor_left a)
    (OneSidedTagObstruction.flat_integrates (anchor_left a) _) g x y

private theorem read (g : Integrates G a b) (x : Inside a b X) (y : Inside a b Y)
    (s : Orientation a b X Y) : Agree (intrinsic G x y) (directed G s) :=
  PaddedAnchorChart.directed_read (anchor_left a) g x y s

private theorem mirror {F H : Family} (r : Agree F H) : Agree (OrientedCut.reverse F) (OrientedCut.reverse H) := by
  have h {U V : Family} (a : RelationalTail.Below U V) :
      RelationalTail.Below (OrientedCut.reverse V) (OrientedCut.reverse U) := by
    intro j hj
    obtain ⟨n,e⟩ := a j hj
    refine ⟨n,?_⟩
    intro x y h k p
    obtain ⟨u,hu,rfl⟩ := OrientedCut.late.mp h
    obtain ⟨v,hv,rfl⟩ := OrientedCut.late.mp k
    exact e v u hv hu (OrientedCut.reflected.mp p)
  exact ⟨h r.2,h r.1⟩

def orient_grow (ca : le c a) (bd : le b d) (o : Orientation a b X Y) : Orientation c d X Y :=
  match o with
  | .equal s => .equal s
  | .forward s => .forward (span_grow ca bd s)
  | .backward s => .backward (span_grow ca bd s)

theorem directed_grow (ca : le c a) (bd : le b d) (i : Inclusion G H a b)
    (g : Integrates G a b) (h : Integrates H c d) (o : Orientation a b X Y) :
    Agree (directed G o) (directed H (orient_grow ca bd o)) := by
  cases o with
  | forward s => exact integral_grow ca bd i g h s
  | backward s => exact mirror (integral_grow ca bd i g h s)
  | equal s =>
    have z := (DirectedWindowCalculus.directed_ready g (Orientation.equal s)).2
    exact ⟨z,z⟩

theorem grow (ca : le c a) (bd : le b d) (i : Inclusion G H a b)
    (g : Integrates G a b) (h : Integrates H c d) (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic G x y) (intrinsic H (inside_grow ca bd x) (inside_grow ca bd y)) := by
  have xx := inside_grow ca bd x
  have yy := inside_grow ca bd y
  apply IntrinsicDirectedAnchor.orientation_eliminate (ready g x y) (ready h xx yy) x y
  intro s
  have l := read g x y s
  have r := read h xx yy (orient_grow ca bd s)
  exact NamedGraph.trans (DirectedWindowCalculus.directed_ready h (orient_grow ca bd s)).1
    (NamedGraph.trans (DirectedWindowCalculus.directed_ready g s).1 l (directed_grow ca bd i g h s)) ⟨r.2,r.1⟩

def RationalAgreement (G H : Graph) (e f : Value) :=
  RationalDeterminesRepresented1100.IntervalAgreement G H e f

theorem same_window (g : Integrates G a b) (h : Integrates H a b) (p : RationalAgreement G H a b)
    (x : Inside a b X) (y : Inside a b Y) :
    Agree (intrinsic G x y) (intrinsic H x y) := by
  apply IntrinsicDirectedAnchor.orientation_eliminate (ready g x y) (ready h x y) x y
  intro s
  have m : Agree (directed G s) (directed H s) := by
    cases s with
    | forward t => exact RationalDeterminesRepresented1100.represented_agreement g h p t
    | backward t => exact mirror (RationalDeterminesRepresented1100.represented_agreement g h p t)
    | equal z =>
      have c := (DirectedWindowCalculus.directed_ready g (Orientation.equal z)).2
      exact ⟨c,c⟩
  have l := read g x y s
  have r := read h x y s
  exact NamedGraph.trans (DirectedWindowCalculus.directed_ready h s).1
    (NamedGraph.trans (DirectedWindowCalculus.directed_ready g s).1 l m) ⟨r.2,r.1⟩

theorem overlap (ae : le a e) (fb : le f b) (ce : le c e) (fd : le f d) (ef : lt e f)
    (g : Integrates G a b) (h : Integrates H c d) (p : RationalAgreement G H e f)
    (x : Inside e f X) (y : Inside e f Y) :
    Agree (intrinsic G (inside_grow ae fb x) (inside_grow ae fb y))
      (intrinsic H (inside_grow ce fd x) (inside_grow ce fd y)) := by
  have gl := (IntrinsicNamedAddition.restrict g ae ef fb).1
  have hl := (IntrinsicNamedAddition.restrict h ce ef fd).1
  have l := grow ae fb (fun _ _ _ _ z=>z) gl g x y
  have r := grow ce fd (fun _ _ _ _ z=>z) hl h x y
  exact NamedGraph.trans (ready hl x y).1
    (NamedGraph.trans (ready gl x y).1 ⟨l.2,l.1⟩ (same_window gl hl p x y)) r


theorem rational_from_intrinsic (g : Integrates G a b) (h : Integrates H a b)
    (p : ∀ (X Y : Point) (x : Inside a b X) (y : Inside a b Y),
      Agree (intrinsic G x y) (intrinsic H x y)) : RationalAgreement G H a b := by
  intro x y ax xy yb
  have s := IntrinsicNamedAddition.rational_span ax xy yb
  have u : Inside a b (rat x) := ⟨s.1,fun q h=>TubePatch.smaller xy (weak (TubePatch.larger yb h))⟩
  have v : Inside a b (rat y) := ⟨fun q h=>TubePatch.smaller (TubePatch.smaller h ax) (weak xy),s.2.2⟩
  have gg := IntrinsicNamedAddition.restrict g ax xy yb
  have hh := IntrinsicNamedAddition.restrict h ax xy yb
  have l := read g u v (Orientation.forward s)
  have r := read h u v (Orientation.forward s)
  exact NamedGraph.trans (WindowRate.restriction g.1 g.2 s).1 gg.2
    (NamedGraph.trans (ready g u v).1 ⟨l.2,l.1⟩
      (NamedGraph.trans (ready h u v).1 (p _ _ u v)
        (NamedGraph.trans (WindowRate.restriction h.1 h.2 s).1 r ⟨hh.2.2,hh.2.1⟩)))

theorem exact_criterion (g : Integrates G a b) (h : Integrates H a b) :
    RationalAgreement G H a b ↔
      ∀ (X Y : Point) (x : Inside a b X) (y : Inside a b Y),
        Agree (intrinsic G x y) (intrinsic H x y) :=
  ⟨fun p _ _ x y=>same_window g h p x y,rational_from_intrinsic g h⟩

#print axioms rational_from_intrinsic
#print axioms exact_criterion
#print axioms partition_grow
#print axioms integral_grow
#print axioms grow
#print axioms same_window
#print axioms overlap
end IntrinsicWindowTransport
