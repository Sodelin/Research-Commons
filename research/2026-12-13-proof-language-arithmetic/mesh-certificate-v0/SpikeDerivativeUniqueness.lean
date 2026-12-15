import SpikeSeamNoDerivative
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point)
open Spike.Stack.Twin.Stair
open ModulusZone (Value)
open RealWindow (Span)

variable {a b : Value} {T Z W : Point} {F : Data}

/-- Any two neighborhoods of the same represented center admit a shared
    test span. The span stays in the original window. -/
def JointSpanSupply (a b : Value) (T : Point) : Prop :=
  ∀ p q x y, T.L p → T.U q → T.L x → T.U y →
    ∃ X Y : Point, Span a b X Y ∧ X.L p ∧ Y.U q ∧ X.L x ∧ Y.U y

theorem unique_strict_slope (s : JointSpanSupply a b T)
    (h : StrictDerivative F a b T Z) (g : StrictDerivative F a b T W) :
    CutHost.Same Z W := by
  apply overlap_same
  intro l u zl zu x y wx wy
  obtain ⟨p,q,tp,tq,e⟩ := bracket_secants h zl zu
  obtain ⟨r,t,tr,tt,f⟩ := bracket_secants g wx wy
  obtain ⟨X,Y,v,xp,yq,xr,yt⟩ := s p q r t tp tq tr tt
  obtain ⟨j,k,m⟩ := e X Y v xp yq
  exact ⟨_,j,k,m,(f X Y v xr yt).2⟩

/-- One empty test neighborhood makes the unguarded derivative predicate
    true of every candidate, even without an ordinary integral. -/
theorem empty_neighborhood_vacuity {p q : Value} (lp : T.L p) (uq : T.U q)
    (empty : ∀ X Y : Point, Span a b X Y → X.L p → Y.U q → False) :
    StrictDerivative F a b T Z := by
  intro _ _
  obtain ⟨m,hm,f⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower lp) (RealGrid.upper uq)
  refine ⟨m,hm,?_⟩
  intro X Y v x y
  exact False.elim (empty X Y v
    ((RealGrid.tests X p).1.mp (f _ x).1) ((RealGrid.tests Y q).2.mp (f _ y).2))

theorem interior_joint_spans (ab : CutHost.less (CutHost.rat a) (CutHost.rat b))
    (t : ClosureTag.Inside a b T) : JointSpanSupply a b T :=
  fun _ _ _ _ => joint_span ab t

/-- An exterior right center always supplies an empty neighborhood. -/
theorem strictly_right_vacuous (h : CutHost.less (CutHost.rat b) T) :
    StrictDerivative F a b T Z := by
  obtain ⟨p,bp,tp⟩ := h
  obtain ⟨q,tq⟩ := T.right
  apply empty_neighborhood_vacuity tp tq
  intro X Y s xp _
  exact X.core.apart p xp (passU (CutHost.asymm s.2.1) (s.2.2 p bp))

/-- An exterior left center always supplies an empty neighborhood. -/
theorem strictly_left_vacuous (h : CutHost.less T (CutHost.rat a)) :
    StrictDerivative F a b T Z := by
  obtain ⟨q,tq,qa⟩ := h
  obtain ⟨p,tp⟩ := T.left
  apply empty_neighborhood_vacuity tp tq
  intro X Y s _ yq
  exact Y.core.apart q (passL (CutHost.asymm s.2.1) (s.1 q qa)) yq

#print axioms unique_strict_slope
#print axioms empty_neighborhood_vacuity
#print axioms interior_joint_spans
#print axioms strictly_right_vacuous
#print axioms strictly_left_vacuous
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
