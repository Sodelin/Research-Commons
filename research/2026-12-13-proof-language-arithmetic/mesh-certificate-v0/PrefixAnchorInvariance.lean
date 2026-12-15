import SignedPrefixRectangle
set_option autoImplicit false
namespace PrefixAnchorInvariance
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open RealWindow (Span readings)
open RelationalTail (Family Supply Cauchy Below Lower Upper)
open NamedGraph (Agree)
open PrimitiveIncrement (difference)
open CalibrationCharacterization (Ready)
open OrdinaryFreeSeam (Integrates)
variable {a b c d : Value} {G H : Graph} {O O' P P' X Y U V : Point}

private theorem rd (g : Integrates G a b) (s : Span a b X Y) : Ready (readings G a b X Y) :=
  ⟨(RealWindow.restriction g.1 g.2 s).1,MixedCriterion.law (RealWindow.restriction g.1 g.2 s).2⟩

private theorem dr {F G : Family} (f : Ready F) (g : Ready G) : Ready (difference F G) :=
  ⟨PrimitiveIncrement.supply f.1 g.1,PrimitiveIncrement.below f.2 g.2⟩

private theorem splice {O X Y : Point} (l : Span a b O X) (r : Span a b X Y) : Span a b O Y :=
  ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩

def crossGap (G H : Graph) (a b c d : Value) (O P X Y U V : Point) : Family :=
  difference (difference (readings G a b O Y) (readings H c d P V))
    (difference (readings G a b O X) (readings H c d P U))

theorem gap_ready (g : Integrates G a b) (h : Integrates H c d)
    (x : Span a b O X) (y : Span a b X Y) (u : Span c d P U) (v : Span c d U V) :
    Ready (crossGap G H a b c d O P X Y U V) :=
  dr (dr (rd g (splice x y)) (rd h (splice u v))) (dr (rd g x) (rd h u))

/-- Both crossed gaps can change; their signed contrast is intrinsic to the two queried intervals. -/
theorem exact (g : Integrates G a b) (h : Integrates H c d)
    (x : Span a b O X) (y : Span a b X Y) (u : Span c d P U) (v : Span c d U V) :
    Agree (crossGap G H a b c d O P X Y U V)
      (difference (readings G a b X Y) (readings H c d U V)) := by
  have rgY := rd g (splice x y)
  have rgX := rd g x
  have rhV := rd h (splice u v)
  have rhU := rd h u
  have e := CalibrationCharacterization.interchange rgY rhV rgX rhU
  exact NamedGraph.trans (dr (dr rgY rgX) (dr rhV rhU)).1 e
    (PrimitiveIncrement.congr (SignedPrefixRectangle.subtract g x y) (SignedPrefixRectangle.subtract h u v))

theorem relocate (g : Integrates G a b) (h : Integrates H c d)
    (x : Span a b O X) (x' : Span a b O' X) (y : Span a b X Y)
    (u : Span c d P U) (u' : Span c d P' U) (v : Span c d U V) :
    Agree (crossGap G H a b c d O P X Y U V) (crossGap G H a b c d O' P' X Y U V) := by
  have t := exact g h x' y u' v
  exact NamedGraph.trans (dr (rd g y) (rd h v)).1 (exact g h x y u v) ⟨t.2,t.1⟩

theorem all_tests (g : Integrates G a b) (h : Integrates H c d)
    (x : Span a b O X) (x' : Span a b O' X) (y : Span a b X Y)
    (u : Span c d P U) (u' : Span c d P' U) (v : Span c d U V) (q : Value) :
    (Lower (crossGap G H a b c d O P X Y U V) q ↔ Lower (crossGap G H a b c d O' P' X Y U V) q) ∧
    (Upper (crossGap G H a b c d O P X Y U V) q ↔ Upper (crossGap G H a b c d O' P' X Y U V) q) :=
  FixedSorted.both (gap_ready g h x y u v).1 (gap_ready g h x' y u' v).1 (relocate g h x x' y u u' v) q

theorem compare_invariant (g : Integrates G a b) (h : Integrates H c d)
    (x : Span a b O X) (x' : Span a b O' X) (y : Span a b X Y)
    (u : Span c d P U) (u' : Span c d P' U) (v : Span c d U V) :
    (Below (difference (readings G a b O Y) (readings H c d P V))
        (difference (readings G a b O X) (readings H c d P U))) ↔
    (Below (difference (readings G a b O' Y) (readings H c d P' V))
        (difference (readings G a b O' X) (readings H c d P' U))) :=
  (SignedPrefixRectangle.compare g h x y u v).symm.trans (SignedPrefixRectangle.compare g h x' y u' v)


/-- The anchor shifts at the two crossed endpoints are exactly equal. -/
theorem common_offset (g : Integrates G a b) (h : Integrates H c d)
    (x : Span a b O X) (x' : Span a b O' X) (y : Span a b X Y)
    (u : Span c d P U) (u' : Span c d P' U) (v : Span c d U V) :
    Agree (difference
       (difference (readings G a b O' Y) (readings H c d P' V))
       (difference (readings G a b O Y) (readings H c d P V)))
      (difference
       (difference (readings G a b O' X) (readings H c d P' U))
       (difference (readings G a b O X) (readings H c d P U))) := by
  have a := dr (rd g (splice x' y)) (rd h (splice u' v))
  have b := dr (rd g x') (rd h u')
  have c := dr (rd g (splice x y)) (rd h (splice u v))
  have d := dr (rd g x) (rd h u)
  have e := relocate g h x x' y u u' v
  exact (CalibrationCharacterization.rectangle a b c d).mp ⟨e.2,e.1⟩

#print axioms common_offset
#print axioms gap_ready
#print axioms exact
#print axioms relocate
#print axioms all_tests
#print axioms compare_invariant
end PrefixAnchorInvariance
