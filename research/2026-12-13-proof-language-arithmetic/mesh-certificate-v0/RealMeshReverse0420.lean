import RealTagTree0420
import WeightedReal0420
import ActualExpDerivative0415
set_option autoImplicit false
namespace CoefficientPole.RealMeshReverse0420
open CutHost (Point less)
open RelationalTail (Family Late)
open MetricChart (Close)
open NamedGraph (Agree)
open PiecewiseMesh (pair)
open PrimitiveIncrement (difference)
open RealGrid (guess Fine Tagged score)
open WeightedReal0420 (Cell)
open OptionalTailBudget (AbsAtMost)
open WindowSlope (area)
open EndpointMotion (add)
open OrientedCut (neg)
open GaugeLedger (unit)

def increment (P : Point → Point) (A B : Point) : Family :=
  difference (guess (P B)) (guess (P A))

/-- Each locally controlled finite completed mesh has an exact readout
    of the primitive as a separate name, and the tagged score differs
    by at most whole width divided by precision on coordinated late reads. -/
theorem comparison {G : RealTagTree0420.Graph} {k e : Int} (E : 0<e)
    (P : Point → Point)
    (control : ∀ A B T V, less A B → Fine k A B → Tagged A T B → G T V →
      Close e (SignedQuotient.rate (guess A) (guess (P A)) (guess B) (guess (P B))) (guess V))
    {X Y : Point} {S : Family} (h : RealTagTree0420.Tree G k X Y S) :
    ∃ H : Family, RateGate.Ready H ∧ Agree H (increment P X Y) ∧ Cell E (guess X) (guess Y) H S := by
  induction h with
  | @leaf A B T V AB F T0 G0 =>
    have a := RealGrid.ready (P A)
    have b := RealGrid.ready (P B)
    let r : RateGate.Ready (increment P A B) :=
      ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.below b.2 a.2⟩
    exact ⟨_,r,⟨r.2,r.2⟩,WeightedReal0420.ofRate E a.1 b.1 (RealGrid.supply V)
      (WindowRate.wide AB) (control A B T V AB F T0 G0)⟩
  | @join A B C S U t v p q =>
    obtain ⟨H,R,HI,C1⟩ := p
    obtain ⟨J,Q,JI,C2⟩ := q
    have a := RealGrid.ready (P A)
    have b := RealGrid.ready (P B)
    have c := RealGrid.ready (P C)
    exact ⟨pair H J,⟨PiecewiseMesh.supply.mpr ⟨R.1,Q.1⟩,PiecewiseMesh.close R.2 Q.2⟩,
      NamedGraph.trans (PiecewiseMesh.supply.mpr
        ⟨PrimitiveIncrement.supply b.1 a.1,PrimitiveIncrement.supply c.1 b.1⟩)
        (DirectedWindowCalculus.pair_agree HI JI)
        (DirectedWindowCalculus.cocycle_names a b c),
      WeightedReal0420.join E (RealGrid.supply B)
        (WeightedReal0420.ordered (WindowRate.wide (RealTagTree0420.ordered t)))
        (WeightedReal0420.ordered (WindowRate.wide (RealTagTree0420.ordered v))) C1 C2⟩

open CompletedDeductiveExp0400 (exp)

/-- A completed tag itself supplies a precision neighborhood. With
    strictly ordered endpoints inside it, the true exp increment and
    the true exp(tag)-weighted score satisfy a local width error bound. -/
theorem expTag (T : Point) {e : Int} (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∀ A B : Point, less A B →
      Close m (guess T) (guess A) → Close m (guess T) (guess B) →
      Cell E (guess A) (guess B) (increment exp A B) (score A B (exp T)) := by
  obtain ⟨m,M,H⟩ := ActualExpDerivative0415.derivative T e E
  exact ⟨m,M,fun A B AB CA CB => WeightedReal0420.ofRate E
    (RealGrid.supply (exp A)) (RealGrid.supply (exp B)) (RealGrid.supply (exp T))
    (WindowRate.wide AB) (NamedContinuity.reverse (H A B (.inl AB) CA CB))⟩

#print axioms comparison
#print axioms expTag
end CoefficientPole.RealMeshReverse0420
