import PrimitiveEndpointCauchy
set_option autoImplicit false
namespace PrimitiveGraphIndependence0930
open ModulusZone (Value)
open RationalDensity (Graph)
open CutHost (Point)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open RelationalTail (Supply Lower Upper)
open RationalOrdinateRepair (RationalSamples sampled_law)
open CompletedLocalGauge (PrimitiveLaw)
open RealWindow (Span readings)
open RationalCancellationTransfer (image)
variable {G H : Graph} {P : Value → Value} {a b : Value} {X Y T V : Point}

private theorem late_image (T : Point) (p : Supply (NamedWindowTransfer.restrict a b T)) :
    Supply (image P a b T) := by
  intro n
  obtain ⟨x,i,ni,p⟩ := p n
  exact ⟨P x,i,ni,x,p,rfl⟩

/-- The graphs need not share any tags or ordinates. They each report
    compatible samples of one primitive; the shared primitive fixes the cut. -/
theorem integrals (g : Integrates G a b) (h : Integrates H a b)
    (sg : RationalSamples G P a b) (sh : RationalSamples H P a b)
    (p : ∀ T, Inside a b T → ∃ V, PrimitiveLaw P a b T V)
    (bisection : GaugeBar.Bar a b) (span : Span a b X Y) :
    NamedGraph.Agree (readings G a b X Y) (readings H a b X Y) := by
  have A := PrimitiveEndpointCauchy.represented g sg p bisection span
  have B := PrimitiveEndpointCauchy.represented h sh p bisection span
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply (OrdinaryTag.supply.mp g.1).2 span
  exact NamedGraph.trans (PrimitiveIncrement.supply (late_image Y sy) (late_image X sx))
    A ⟨B.2,B.1⟩

theorem strict_tests (g : Integrates G a b) (h : Integrates H a b)
    (sg : RationalSamples G P a b) (sh : RationalSamples H P a b)
    (p : ∀ T, Inside a b T → ∃ V, PrimitiveLaw P a b T V)
    (bisection : GaugeBar.Bar a b) (span : Span a b X Y) (v : Value) :
    (Lower (readings G a b X Y) v ↔ Lower (readings H a b X Y) v) ∧
    (Upper (readings G a b X Y) v ↔ Upper (readings H a b X Y) v) :=
  FixedSorted.both (RealWindow.restriction g.1 g.2 span).1
    (RealWindow.restriction h.1 h.2 span).1 (integrals g h sg sh p bisection span) v

theorem forward_without_bar (g : Integrates G a b) (h : Integrates H a b)
    (sg : RationalSamples G P a b) (sh : RationalSamples H P a b)
    (p : PrimitiveLaw P a b T V) :
    WindowFTC.Limit G a b T V ∧ WindowFTC.Limit H a b T V :=
  ⟨WindowFTC.limit g.1 g.2 (sampled_law sg p),WindowFTC.limit h.1 h.2 (sampled_law sh p)⟩

#print axioms integrals
#print axioms strict_tests
#print axioms forward_without_bar
end PrimitiveGraphIndependence0930
