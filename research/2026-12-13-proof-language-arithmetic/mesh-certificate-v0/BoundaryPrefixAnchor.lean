import PrefixAnchorInvariance
set_option autoImplicit false
namespace BoundaryPrefixAnchor
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open RealWindow (Span readings)
open RelationalTail (Family Late Supply Cauchy Below Lower Upper lower_cutoff)
open NamedGraph (Agree constant)
open PrimitiveIncrement (difference)
open CalibrationCharacterization (Ready)
open OrdinaryFreeSeam (Integrates)
open MovingWindow (atom)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic
variable {a b c d : Value} {G H : Graph} {O P O' P' X Y U V : Point}

inductive Placement (a b : Value) (O X : Point) : Type
  | coincident : CutHost.Same O X → Placement a b O X
  | earlier : Span a b O X → Placement a b O X

def at_start (a b : Value) (x : Point) : Placement a b x x :=
  .coincident (fun _=>⟨Iff.rfl,Iff.rfl⟩)

def initial (G : Graph) (p : Placement a b O X) : Family :=
  match p with
  | .coincident _ => constant (atom 0)
  | .earlier _ => readings G a b O X

private theorem idpoint (Y : Point) : CutHost.Same Y Y := fun _=>⟨Iff.rfl,Iff.rfl⟩

theorem finish_span (p : Placement a b O X) (h : Span a b X Y) : Span a b O Y := by
  cases p with
  | coincident e => exact (EndpointCutTransport1055.span_transport e (idpoint Y)).mpr h
  | earlier s => exact ⟨s.1,CutHost.trans s.2.1 h.2.1,h.2.2⟩

private theorem rd (g : Integrates G a b) (s : Span a b X Y) : Ready (readings G a b X Y) :=
  ⟨(RealWindow.restriction g.1 g.2 s).1,MixedCriterion.law (RealWindow.restriction g.1 g.2 s).2⟩

private theorem dr {F G : Family} (f : Ready F) (g : Ready G) : Ready (difference F G) :=
  ⟨PrimitiveIncrement.supply f.1 g.1,PrimitiveIncrement.below f.2 g.2⟩

private theorem zero_ready : Ready (constant (atom 0)) := by
  refine ⟨fun n=>⟨_,n,Nat.le_refl _,rfl⟩,?_⟩
  intro j hj
  refine ⟨0,?_⟩
  rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ bad
  exact noLt (refl _) (RelationalTail.pos hj bad)

theorem start_ready (g : Integrates G a b) (p : Placement a b O X) : Ready (initial G p) := by
  cases p with
  | coincident _ => exact zero_ready
  | earlier h => exact rd g h

private theorem minus_zero {F : Family} (f : Ready F) :
    Agree (difference F (constant (atom 0))) F := by
  have d := dr f zero_ready
  apply (RelationalTail.same_iff d.1 f.1 d.2 f.2).mpr
  apply JoinAudit.exact_enough d.1 f.1 d.2 f.2
  intro n
  obtain ⟨x,p⟩ := f.1 n
  refine ⟨_,x,PrimitiveIncrement.late.mpr ⟨x,atom 0,p,⟨n,Nat.le_refl _,rfl⟩,rfl⟩,p,?_⟩
  rw [show OrientedCut.neg (atom 0)=atom 0 from rfl]
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,Int.add_zero,timesComm x.d 1,Int.one_mul]

theorem subtract (g : Integrates G a b) (p : Placement a b O X) (s : Span a b X Y) :
    Agree (difference (readings G a b O Y) (initial G p)) (readings G a b X Y) := by
  cases p with
  | coincident e =>
    have q := finish_span (.coincident e) s
    exact NamedGraph.trans (rd g q).1 (minus_zero (rd g q))
      (PrefixDeterminesIntegral.aliases g q e (idpoint Y))
  | earlier x => exact SignedPrefixRectangle.subtract g x s
private theorem chain {F G H : Family} (s : Supply G) (p : Below F G) (q : Below G H) : Below F H := by
  intro j hj
  have h := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := p _ h
  obtain ⟨k,g⟩ := q _ h
  obtain ⟨y,l⟩ := s (i+k)
  refine ⟨i+k,?_⟩
  intro x z hx hz e
  exact (RelationalTail.split e y).elim
    (g y z (lower_cutoff (Nat.le_add_left k i) l) (lower_cutoff (Nat.le_add_left k i) hz))
    (f x y (lower_cutoff (Nat.le_add_right i k) hx) (lower_cutoff (Nat.le_add_right i k) l))


theorem compare (g : Integrates G a b) (h : Integrates H c d)
    (p : Placement a b O X) (q : Placement c d P U) (s : Span a b X Y) (t : Span c d U V) :
    Below (readings G a b X Y) (readings H c d U V) ↔
      Below (difference (readings G a b O Y) (readings H c d P V))
        (difference (initial G p) (initial H q)) := by
  have a := rd g (finish_span p s)
  have b := start_ready g p
  have c := rd h (finish_span q t)
  have e := start_ready h q
  have lp := subtract g p s
  have rq := subtract h q t
  have r := SignedPrefixRectangle.rectangle a b c e
  constructor
  · intro w
    exact r.mp (chain (rd h t).1 (chain (rd g s).1 lp.1 w) rq.2)
  · intro w
    exact chain (dr c e).1 (chain (dr a b).1 lp.2 (r.mpr w)) rq.1

def contrast (G H : Graph) (p : Placement a b O X) (q : Placement c d P U) (Y V : Point) :=
  difference (difference (readings G a b O Y) (readings H c d P V))
    (difference (initial G p) (initial H q))

theorem contrast_exact (g : Integrates G a b) (h : Integrates H c d)
    (p : Placement a b O X) (q : Placement c d P U) (s : Span a b X Y) (t : Span c d U V) :
    Agree (contrast G H p q Y V) (difference (readings G a b X Y) (readings H c d U V)) := by
  have a := rd g (finish_span p s)
  have b := start_ready g p
  have c := rd h (finish_span q t)
  have e := start_ready h q
  exact NamedGraph.trans (dr (dr a b) (dr c e)).1
    (CalibrationCharacterization.interchange a c b e) (PrimitiveIncrement.congr (subtract g p s) (subtract h q t))

theorem contrast_relocate (g : Integrates G a b) (h : Integrates H c d)
    (p : Placement a b O X) (q : Placement c d P U)
    (p' : Placement a b O' X) (q' : Placement c d P' U) (s : Span a b X Y) (t : Span c d U V) :
    Agree (contrast G H p q Y V) (contrast G H p' q' Y V) := by
  have e := contrast_exact g h p' q' s t
  exact NamedGraph.trans (dr (rd g s) (rd h t)).1 (contrast_exact g h p q s t) ⟨e.2,e.1⟩

theorem normalize (g : Integrates G a b) (h : Integrates H c d)
    (p : Placement a b O X) (q : Placement c d P U) (s : Span a b X Y) (t : Span c d U V) :
    Agree (contrast G H p q Y V) (contrast G H (at_start a b X) (at_start c d U) Y V) :=
  contrast_relocate g h p q (at_start a b X) (at_start c d U) s t

#print axioms normalize
#print axioms finish_span
#print axioms start_ready
#print axioms subtract
#print axioms compare
#print axioms contrast_exact
#print axioms contrast_relocate
end BoundaryPrefixAnchor
