import SpikeDerivativeUniqueness
import SpikeOriginDerivative
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open CutHost (Point rat less)
open Spike.Stack.Twin.Stair
open ModulusZone (Value)
open RealWindow (Span)
open ClosureTag (Inside)
open SignedOrderCore PairArithmetic
open MetricChart (Close)
open RealGrid (guess)
open MovingWindow (atom)
variable {a b : Value} {T Z X Y : Point}

theorem span_positive (s : Span a b X Y) : CutAudit.lt a b := by
  obtain ⟨p,xp,yp⟩ := s.2.1
  obtain ⟨q,pq,yq⟩ := Y.core.left p yp
  exact TubePatch.smaller (TubePatch.larger (order (fun e => X.core.apart _ (s.1 _ e) xp)) pq)
    (order (fun e => Y.core.apart _ yq (s.2.2 _ e)))

theorem joint_iff : JointSpanSupply a b T ↔ CutAudit.lt a b ∧ Inside a b T := by
  refine ⟨?_,fun h => interior_joint_spans (CutHost.embed.mpr h.1) h.2⟩
  intro h
  obtain ⟨p,hp⟩ := T.left
  obtain ⟨q,hq⟩ := T.right
  obtain ⟨X,Y,s,_⟩ := h _ _ _ _ hp hq hp hq
  refine ⟨span_positive s,?_,?_⟩
  · intro x xa
    obtain ⟨y,xy,ya⟩ := (rat a).core.left x xa
    apply (T.core.locate _ _ xy).resolve_right
    intro ty
    obtain ⟨A,B,v,_,by',_⟩ := h _ _ _ _ hp ty hp hq
    exact B.core.apart _ ((Path.endpoints v).2.1 y ya) by'
  intro x bx
  obtain ⟨y,yx,by'⟩ := (rat b).core.right x bx
  apply (T.core.locate _ _ yx).resolve_left
  intro ty
  obtain ⟨A,B,v,ay,_⟩ := h _ _ _ _ ty hq hp hq
  exact A.core.apart _ ay ((Path.endpoints v).1.2 y by')

def FixedSupply (a b : Value) (T : Point) :=
  ∀ m : Int, 0 < m → ∃ x : Value,
    (Span a b (rat x) T ∨ Span a b T (rat x)) ∧ Close m (guess T) (guess (rat x))

theorem fixed_iff : FixedSupply a b T ↔ JointSpanSupply a b T := by
  constructor
  · intro f
    obtain ⟨_,s,_⟩ := f 1 (positive 0)
    exact joint_iff.mpr (s.elim
      (fun v => ⟨span_positive v,(Path.endpoints v).2⟩)
      (fun v => ⟨span_positive v,(Path.endpoints v).1⟩))
  intro h m hm
  obtain ⟨ab,t⟩ := joint_iff.mp h
  obtain ⟨i,o,c,e,y⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 hm
  have ti := (RealGrid.tests T i).1.mp c
  have to' := (RealGrid.tests T o).2.mp e
  cases CutHost.cotrans (CutHost.embed.mpr ab) T with
  | inl r =>
    obtain ⟨u,v,au,iu,uv,_,tv⟩ := slit r (last r) ti to'
    have f := CutHost.left.mpr tv
    exact ⟨v,.inl ⟨fun _ x => TubePatch.smaller x (transV (weak au) (weak uv)),f,t.2⟩,
      y _ (RealGrid.lower (X:=rat v) (TubePatch.larger iu uv)) (RealGrid.upper (to_right f to'))⟩
  | inr r =>
    obtain ⟨s,w,ts,_,st,to'',bt⟩ := slit r (first r) ti to'
    have g := CutHost.right.mpr ts
    exact ⟨s,.inr ⟨t.1,g,fun _ x => TubePatch.larger (transV (weak st) (weak bt)) x⟩,
      y _ (RealGrid.lower (to_left g ti)) (RealGrid.upper (X:=rat s) (TubePatch.smaller st to''))⟩

theorem origin_joint : JointSpanSupply (atom 0) (val 0) origin :=
  interior_joint_spans (dyadic_positive 0) (first (dyadic_positive 0))

theorem origin_unique (h : StrictDerivative wave (atom 0) (val 0) origin Z) :
    CutHost.Same Z origin := unique_strict_slope origin_joint h origin_derivative

#print axioms span_positive
#print axioms joint_iff
#print axioms fixed_iff
#print axioms origin_joint
#print axioms origin_unique
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
