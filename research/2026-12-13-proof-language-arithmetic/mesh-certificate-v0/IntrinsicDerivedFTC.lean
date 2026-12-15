import RepresentedEditFTC
import DenseDerivativeRestriction
import SpikeSpanActivity
set_option autoImplicit false
namespace IntrinsicDerivedFTC
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutHost (Point rat)
open CutAudit (lt)
open WindowSlope (le)
open ClosureTag (Inside)
open OrdinaryFreeSeam (Integrates)
open RepresentedEditFTC (Extends)
open RealWindow (Span)
open RealGrid (guess)
open MetricChart (Close)
open WindowRate (rate)
open RelationalTail (Lower Upper)
open SignedOrderCore PairArithmetic
open Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
variable {G H J : Graph} {a b p q r s : Value} {T V W : Point}

/-- The uniqueness test only uses secants between exact rational endpoints. -/
def RationalLimit (G : Graph) (a b : Value) (T V : Point) : Prop :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    ∀ x y : Value, Span a b (rat x) (rat y) →
      Close m (guess T) (guess (rat x)) → Close m (guess T) (guess (rat y)) →
      Close k (guess V) (rate G a b (rat x) (rat y))

theorem rational_of_limit (h : WindowFTC.Limit G a b T V) : RationalLimit G a b T V := by
  intro j hj
  obtain ⟨m,hm,f⟩ := h j hj
  exact ⟨m,hm,fun _ _ s x y=>(f _ _ s x y).1⟩

theorem rational_brackets (h : RationalLimit G a b T V) (lp : V.L p) (uq : V.U q) :
    ∃ l u, T.L l ∧ T.U u ∧
      ∀ x y : Value, Span a b (rat x) (rat y) → (rat x).L l → (rat y).U u →
        Lower (rate G a b (rat x) (rat y)) p ∧ Upper (rate G a b (rat x) (rat y)) q := by
  obtain ⟨k,hk,e⟩ := MetricChart.slack (RealGrid.supply V) (RealGrid.lower lp) (RealGrid.upper uq)
  obtain ⟨m,hm,f⟩ := h k hk
  obtain ⟨i,j,g,d,t⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 hm
  refine ⟨i,j,(RealGrid.tests T i).1.mp g,(RealGrid.tests T j).2.mp d,?_⟩
  intro x y s xi yj
  have xj := CutHost.right.mp (CutHost.trans s.2.1 (CutHost.right.mpr yj))
  have yi := CutHost.left.mp (CutHost.trans (CutHost.left.mpr xi) s.2.1)
  exact e _ (f x y s (t _ (RealGrid.lower xi) (RealGrid.upper xj))
    (t _ (RealGrid.lower yi) (RealGrid.upper yj)))

theorem rational_spans (ab : lt a b) (t : Inside a b T)
    (p' : T.L p) (q' : T.U q) (r' : T.L r) (s' : T.U s) :
    ∃ x y : Value, Span a b (rat x) (rat y) ∧
      (rat x).L p ∧ (rat y).U q ∧ (rat x).L r ∧ (rat y).U s := by
  obtain ⟨i,ti,ip,ir⟩ : ∃ i, T.L i ∧ le p i ∧ le r i := by
    by_cases z : p.v*r.d<r.v*p.d
    · exact ⟨r,r',weak z,refl _⟩
    exact ⟨p,p',refl _,order z⟩
  obtain ⟨j,tj,jq,js⟩ : ∃ j, T.U j ∧ le j q ∧ le j s := by
    by_cases z : q.v*s.d<s.v*q.d
    · exact ⟨q,q',refl _,weak z⟩
    exact ⟨s,s',order z,refl _⟩
  obtain ⟨c,ic,tc⟩ := T.core.left _ ti
  obtain ⟨d,dj,td⟩ := T.core.right _ tj
  obtain ⟨m,n,am,cm,mn,nd,nb⟩ := Spike.Stack.slit (CutHost.embed.mpr ab) t tc td
  have mi : (rat m).L i := TubePatch.smaller ic cm
  have nj : (rat n).U j := TubePatch.larger nd dj
  exact ⟨m,n,⟨fun _ h=>TubePatch.smaller h (weak am),CutHost.embed.mpr mn,
    fun _ h=>TubePatch.larger (weak nb) h⟩,CutAudit.down (rat m).core ip mi,
    CutAudit.up (rat n).core jq nj,CutAudit.down (rat m).core ir mi,CutAudit.up (rat n).core js nj⟩

theorem unique_rational (g : Integrates G a b) (t : Inside a b T)
    (v : RationalLimit G a b T V) (w : RationalLimit G a b T W) : CutHost.Same V W := by
  have ab := (OrdinaryTag.supply.mp g.1).1
  apply overlap_same
  intro l u vl vu x y wx wy
  obtain ⟨p,q,tp,tq,f⟩ := rational_brackets v vl vu
  obtain ⟨r,s,tr,ts,e⟩ := rational_brackets w wx wy
  obtain ⟨i,j,ij,ip,jq,ir,js⟩ := rational_spans ab t tp tq tr ts
  exact ⟨_,(WindowRate.ready (WindowRate.restriction g.1 g.2 ij)).1,
    (f i j ij ip jq).1,(f i j ij ip jq).2,(e i j ij ir js).1,(e i j ij ir js).2⟩

/-- A clean reference needs only density and thinness at this particular center;
    integrability is inherited from the edited graph, not supplied separately. -/
theorem reference (g : Integrates G a b) (h : Extends H G) (d : Dense H a b)
    (t : Inside a b T) (thin : WindowFTC.ThinAt H a b T) :
    ∃ V, WindowFTC.Limit G a b T V ∧
      ∀ W, RationalLimit G a b T W → CutHost.Same V W := by
  have r := (DenseDerivativeRestriction.ordinary_cut g h d).1
  obtain ⟨V,_,_,_,j⟩ := WindowFTC.derivative r.1 r.2 t thin
  have v := RepresentedEditFTC.limit h r g j
  exact ⟨V,v,fun W w=>unique_rational g t (rational_of_limit v) w⟩

/-- No common tags, local laws for the edited graph, or choice of privileged
    reference. Compare arbitrary independently constructed reference limits. -/
theorem reference_agree (g : Integrates G a b) (h : Extends H G) (j : Extends J G)
    (dh : Dense H a b) (dj : Dense J a b) (t : Inside a b T)
    (lh : WindowFTC.Limit H a b T V) (lj : WindowFTC.Limit J a b T W) :
      CutHost.Same V W := by
  have gh := (DenseDerivativeRestriction.ordinary_cut g h dh).1
  have gj := (DenseDerivativeRestriction.ordinary_cut g j dj).1
  exact unique_rational g t (rational_of_limit (RepresentedEditFTC.limit h gh g lh))
    (rational_of_limit (RepresentedEditFTC.limit j gj g lj))

#print axioms rational_of_limit
#print axioms rational_brackets
#print axioms rational_spans
#print axioms unique_rational
#print axioms reference
#print axioms reference_agree
end IntrinsicDerivedFTC
