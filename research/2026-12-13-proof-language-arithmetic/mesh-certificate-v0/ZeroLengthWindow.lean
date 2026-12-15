import BoundaryPrefixAnchor
set_option autoImplicit false
namespace ZeroLengthWindow
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open RealWindow (Span readings)
open RelationalTail (Family Supply Cauchy Below Lower Upper lower_cutoff)
open NamedGraph (Agree constant)
open PrimitiveIncrement (difference)
open CalibrationCharacterization (Ready self_zero)
open OrdinaryFreeSeam (Integrates)
open BoundaryPrefixAnchor (Placement initial)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic
variable {a b c d : Value} {G H : Graph} {O P X Y U V : Point}

private theorem idpoint (Y : Point) : CutHost.Same Y Y := fun _=>⟨Iff.rfl,Iff.rfl⟩

def compose (p : Placement a b O X) (q : Placement a b X Y) : Placement a b O Y :=
  match p,q with
  | .coincident e,.coincident f => .coincident (fun z=>⟨(e z).1.trans (f z).1,(e z).2.trans (f z).2⟩)
  | .coincident e,.earlier f => .earlier ((EndpointCutTransport1055.span_transport e (idpoint Y)).mpr f)
  | .earlier e,.coincident f => .earlier ((EndpointCutTransport1055.span_transport (idpoint O) f).mp e)
  | .earlier e,.earlier f => .earlier ⟨e.1,CutHost.trans e.2.1 f.2.1,f.2.2⟩

private theorem dr {F G : Family} (f : Ready F) (g : Ready G) : Ready (difference F G) :=
  ⟨PrimitiveIncrement.supply f.1 g.1,PrimitiveIncrement.below f.2 g.2⟩

theorem collapsed_exact (e : CutHost.Same X Y) :
    Agree (initial G (Placement.coincident (a:=a) (b:=b) e)) (constant (atom 0)) :=
  by
    have n : Cauchy (constant (atom 0)) := by
      intro j hj
      refine ⟨0,?_⟩
      rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ bad
      exact noLt (refl _) (RelationalTail.pos hj bad)
    exact ⟨n,n⟩

/-- The equal-endpoint branch is zero; it does not invoke an ordinary positive-span mesh. -/
theorem subtract (g : Integrates G a b) (p : Placement a b O X) (q : Placement a b X Y) :
    Agree (difference (initial G (compose p q)) (initial G p)) (initial G q) := by
  cases q with
  | earlier s =>
    cases p with
    | earlier e => exact BoundaryPrefixAnchor.subtract g (.earlier e) s
    | coincident e => exact BoundaryPrefixAnchor.subtract g (.coincident e) s
  | coincident e =>
    cases p with
    | coincident f =>
      exact self_zero (BoundaryPrefixAnchor.start_ready g (Placement.coincident (a:=a) (b:=b) f))
    | earlier t =>
      have rr := BoundaryPrefixAnchor.start_ready g (Placement.earlier t)
      have eq := PrefixDeterminesIntegral.aliases g t (idpoint O) e
      have d := dr rr rr
      exact NamedGraph.trans d.1 (PrimitiveIncrement.congr ⟨eq.2,eq.1⟩ ⟨rr.2,rr.2⟩) (self_zero rr)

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
    (p : Placement a b O X) (q : Placement a b X Y)
    (r : Placement c d P U) (s : Placement c d U V) :
    Below (initial G q) (initial H s) ↔
      Below (difference (initial G (compose p q)) (initial H (compose r s)))
        (difference (initial G p) (initial H r)) := by
  have a := BoundaryPrefixAnchor.start_ready g (compose p q)
  have b := BoundaryPrefixAnchor.start_ready g p
  have c := BoundaryPrefixAnchor.start_ready h (compose r s)
  have d := BoundaryPrefixAnchor.start_ready h r
  have l := subtract g p q
  have rr := subtract h r s
  have e := SignedPrefixRectangle.rectangle a b c d
  constructor
  · intro w
    have s' := BoundaryPrefixAnchor.start_ready h s
    have q' := BoundaryPrefixAnchor.start_ready g q
    exact e.mp (chain s'.1 (chain q'.1 l.1 w) rr.2)
  · intro w
    exact chain (dr c d).1 (chain (dr a b).1 l.2 (e.mpr w)) rr.1

theorem one_zero_left (e : CutHost.Same X Y) (q : Placement c d U V) :
    Below (initial G (Placement.coincident (a:=a) (b:=b) e)) (initial H q) ↔
      Below (constant (atom 0)) (initial H q) := Iff.rfl

theorem one_zero_right (e : CutHost.Same U V) (q : Placement a b X Y) :
    Below (initial G q) (initial H (Placement.coincident (a:=c) (b:=d) e)) ↔
      Below (initial G q) (constant (atom 0)) := Iff.rfl

def recode {X' Y' : Point} (p : Placement a b X Y)
    (x : CutHost.Same X X') (y : CutHost.Same Y Y') : Placement a b X' Y' := by
  cases p with
  | coincident e =>
    exact .coincident (fun z=>⟨((x z).1.symm.trans (e z).1).trans (y z).1,
      ((x z).2.symm.trans (e z).2).trans (y z).2⟩)
  | earlier e => exact .earlier ((EndpointCutTransport1055.span_transport x y).mp e)

theorem recode_exact {X' Y' : Point} (g : Integrates G a b) (p : Placement a b X Y)
    (x : CutHost.Same X X') (y : CutHost.Same Y Y') :
    Agree (initial G p) (initial G (recode p x y)) := by
  cases p with
  | coincident e => exact collapsed_exact e
  | earlier e => exact PrefixDeterminesIntegral.aliases g e x y

#print axioms recode
#print axioms recode_exact
#print axioms compose
#print axioms collapsed_exact
#print axioms subtract
#print axioms compare
#print axioms one_zero_left
#print axioms one_zero_right
end ZeroLengthWindow
