import SpikeSlope
import SpikeAdjoin
set_option autoImplicit false
namespace Spike.Stack
open ModulusZone (Value)
open AdjacentSplice (Same)
open CutAudit (lt)
open EndpointMotion (add)
open RelationalTail (Late Sep Supply Cauchy Family lower_cutoff Lower Upper)
open MixedMesh (stage)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryAdd)
open NamedGraph (Agree)
open RateGate (Ready)
open FamilyFTC (shiftSep)
open CutHost (Point rat less)
open RealGrid (guess)
open ClosureTag (Inside)
open MovingWindow (atom)
open WindowSlope (le)
open GaugeLedger (unit)
variable {a b x y z u v t w d e : Value} {k i j m : Int} {n : Nat}
variable {A B X Y Z T : Point} {l r p q : Value} {F J K : Data}
variable {I O : Type} {c : I → Value} {f : O → Value}

open PiecewiseMesh (pair assemble)
open MovingSeam (Exact PlusCuts)
open WindowSlope (area)
open GridReadout (Tube)
open MovingWindow (Near)
open GaugeReplay (carrySep)
variable {L R S U V W : Family} {E : Point}

open RealWindow (Span)
open RealGrid (Tagged)
open Path (signed)


namespace Twin
open RealGrid (score Fine)
open PrimitiveIncrement (difference)
open Path (accum)


open RelationalTail (Below)
open AdjacentSplice (delta)
variable {C D M N : Point} {P Q H I' : Family → Prop}

namespace Stair
open MetricChart (Close)
open SignedQuotient (rate)

-- The subgraph may be unrelated to the non-selected values of F.
-- Only dense supply and actual membership are retained.
theorem embed_mesh (e : ∀ T Z, J T Z → F T Z) (t : Mesh J m X Y S) :
    Mesh F m X Y S := by
  induction t with
  | leaf o h g i => exact .leaf o h g (e _ _ i)
  | join _ _ l r => exact .join l r

theorem subdom (e : ∀ T Z, J T Z → F T Z) (w : Ready (ordinary F X Y))
    (s : Supply (ordinary J X Y)) :
    Dom (ordinary J X Y) (ordinary F X Y) ∧ Dom (ordinary F X Y) (ordinary J X Y) := by
  have emb {n v} (h : Late (ordinary J X Y) n v) : Late (ordinary F X Y) n v :=
    let ⟨i,j,L,t,a⟩ := h
    ⟨i,j,L,embed_mesh e t,a⟩
  have t : Ready (ordinary J X Y) := by
    refine ⟨s,?_⟩
    intro k hk
    obtain ⟨n,r⟩ := w.2 _ hk
    exact ⟨n,fun _ _ a b => r _ _ (emb a) (emb b)⟩
  exact ⟨cofinal_dom t w (fun n => let ⟨x,h⟩ := s n; ⟨x,x,h,emb h,refl _⟩),
    cofinal_dom w t (fun n => let ⟨x,h⟩ := s n; ⟨x,x,emb h,h,refl _⟩)⟩

-- A dense subgraph on *this span* suffices for the secant enclosure.
theorem dense_bounds (w : Ready (ordinary F (rat a) (rat b))) (z : Span a b X Y)
    (e : ∀ T Z, J T Z → F T Z) (s : Supply (ordinary J X Y))
    (d : ∀ T Z, Tagged X T Y → J T Z → ¬less Z A ∧ ¬less B Z) :
    Dom (guess A) (slope F a b X Y) ∧ Dom (slope F a b X Y) (guess B) := by
  have t := Path.restriction w z
  have u := Path.any_pair w (Path.endpoints z).1 (Path.endpoints z).2
  have h := Path.recover w z
  obtain ⟨j,f⟩ := subdom e t s
  obtain ⟨l,r⟩ := envelope j.lo d
  exact reflect z.2.1 (Path.paths w (Path.endpoints z).1) (Path.paths w (Path.endpoints z).2)
    ((l.chain j).chain ⟨t,u,h.2⟩).bound ((show Dom _ _ from ⟨u,t,h.1⟩).chain (f.chain r)).bound

-- No value at the center need be supplied, even by J.
theorem local_tests (w : Ready (ordinary F (rat a) (rat b)))
    (e : ∀ T Z, J T Z → F T Z) (s : Supply (ordinary J (rat a) (rat b)))
    (f : floorTest J a b T l) (g : ceilTest J a b T u) :
    ∃ p q, T.L p ∧ T.U q ∧ ∀ X Y, Span a b X Y → X.L p → Y.U q →
      Ready (slope F a b X Y) ∧ Lower (slope F a b X Y) l ∧ Upper (slope F a b X Y) u := by
  obtain ⟨i,li,lo⟩ := f
  obtain ⟨j,ju,hi⟩ := g
  obtain ⟨p,q,tp,tq,d⟩ := lo.meet hi
  refine ⟨p,q,tp,tq,?_⟩
  intro X Y z xp yq
  have c : ∀ V W, Tagged X V Y → J V W → ¬less W (rat i) ∧ ¬less (rat j) W := by
    intro V W v h
    have a' : Inside a b V := ⟨fun _ r => v.1 _ (z.1 _ r),fun _ r => v.2 _ (z.2.2 _ r)⟩
    obtain ⟨l',u'⟩ := d _ _ a' (v.1 _ xp) (v.2 _ yq) h
    exact ⟨fun b => W.core.apart i l' (CutHost.right.mp b),
      fun b => W.core.apart j (CutHost.left.mp b) u'⟩
  obtain ⟨x,y⟩ := dense_bounds w z e (Path.supply s z) c
  exact ⟨x.hi,RelationalTail.lower_transfer x.lo.1 x.bound (RealGrid.lower (X:=rat i) li),
    Dom.upper y (RealGrid.upper (X:=rat j) ju)⟩

def StrictDerivative (F : Data) (a b : Value) (T Z : Point) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X Y, Span a b X Y →
    Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
    Ready (slope F a b X Y) ∧ Close k (guess Z) (slope F a b X Y) ∧
      Close k (guess Z) (slope F a b Y X)

theorem differential (w : Ready (ordinary F (rat a) (rat b)))
    (e : ∀ T Z, J T Z → F T Z) (s : Supply (ordinary J (rat a) (rat b)))
    (t : Inside a b T) (h : Small J a b T) :
    StrictDerivative F a b T (completed (active s t) h) := by
  let Z := completed (active s t) h
  intro k hk
  obtain ⟨l,u,vl,vu,bnd⟩ := MetricProbe.tight (RealGrid.supply Z) (RealGrid.ready Z).2 hk
  obtain ⟨p,q,tp,tq,d⟩ := local_tests w e s (T:=T) ((RealGrid.tests Z l).1.mp vl)
    ((RealGrid.tests Z u).2.mp vu)
  obtain ⟨m,hm,g⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower tp) (RealGrid.upper tq)
  refine ⟨m,hm,?_⟩
  intro X Y z x y
  obtain ⟨r,i,j⟩ := d X Y z ((RealGrid.tests X p).1.mp (g _ x).1)
    ((RealGrid.tests Y q).2.mp (g _ y).2)
  have v := bnd _ i j
  exact ⟨r,v,SignedQuotient.change_side.mp v⟩

theorem derivative (w : Ready (ordinary F (rat a) (rat b)))
    (e : ∀ T Z, J T Z → F T Z) (d : Rich J (rat a) (rat b))
    (t : Inside a b T) (h : Small J a b T) :
    ∃ Z, LimitAt J a b T Z ∧ (∀ V, LimitAt J a b T V → CutHost.Same Z V) ∧
      StrictDerivative F a b T Z := by
  have s := available.mpr ⟨(available.mp w.1).1,d⟩
  have f := converges (active s t) h
  exact ⟨_,f,fun _ => unique_limit (active s t) f,differential w e s t h⟩

#print axioms embed_mesh
#print axioms subdom
#print axioms dense_bounds
#print axioms local_tests
#print axioms differential
#print axioms derivative
end Stair
end Twin
end Spike.Stack
