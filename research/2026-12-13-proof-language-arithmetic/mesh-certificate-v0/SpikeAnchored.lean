import SpikeInterior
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

-- First endpoint is fixed. Either sign of a witnessed nonzero
-- displacement is admitted, including the negative signed quotient.
def Anchored (F : Data) (a b : Value) (T Z : Point) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ X, (Span a b X T ∨ Span a b T X) →
    Close m (guess T) (guess X) → Close k (guess Z) (slope F a b T X)

-- Just one left average above the lower threshold and one right
-- average below the upper threshold. No size or closeness constraint.
def Touch (F : Data) (a b : Value) (T Z : Point) :=
  ∀ p q, Z.L p → Z.U q →
    (∃ X, Span a b X T ∧ Lower (slope F a b X T) p) ∧
    (∃ Y, Span a b T Y ∧ Upper (slope F a b T Y) q)

theorem fixed_center (h : StrictDerivative F a b T Z) : Anchored F a b T Z := by
  intro k hk
  obtain ⟨m,hm,j⟩ := h _ hk
  have r := (RealGrid.ready T).2
  have t := NamedContinuity.close_of_agree (X:=guess T) (Y:=guess T) ⟨r,r⟩ hm
  refine ⟨m,hm,?_⟩
  rintro X (l|u) v
  · exact (j X T l v t).2.2
  exact (j T X u t v).2.1

theorem touch (ta : T.L a) (tb : T.U b) (h : Anchored F a b T Z) : Touch F a b T Z := by
  intro p q l r
  obtain ⟨k,hk,d⟩ := MetricChart.slack (RealGrid.supply Z) (RealGrid.lower l) (RealGrid.upper r)
  obtain ⟨m,hm,j⟩ := h _ hk
  obtain ⟨i,o,c,e,y⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 hm
  have ti := (RealGrid.tests T i).1.mp c
  have to' := (RealGrid.tests T o).2.mp e
  have at' := CutHost.left.mpr ta
  have tb' := CutHost.right.mpr tb
  obtain ⟨u,v,au,iu,uv,_,tv⟩ := slit at' (last at') ti to'
  obtain ⟨s,t,ts,_,st,to'',bt⟩ := slit tb' (first tb') ti to'
  have f := CutHost.left.mpr tv
  have g := CutHost.right.mpr ts
  have z : Span a b (rat v) T := ⟨fun _ x => TubePatch.smaller x (transV (weak au) (weak uv)),
    f,fun _ x => CutAudit.up T.core (weak x) tb⟩
  have z' : Span a b T (rat s) := ⟨fun _ x => CutAudit.down T.core (weak x) ta,
    g,fun _ x => TubePatch.larger (transV (weak st) (weak bt)) x⟩
  have x : Close m (guess T) (guess (rat v)) := y _
    (RealGrid.lower (X:=rat v) (TubePatch.larger iu uv)) (RealGrid.upper (to_right f to'))
  have w : Close m (guess T) (guess (rat s)) := y _
    (RealGrid.lower (to_left g ti)) (RealGrid.upper (X:=rat s) (TubePatch.smaller st to''))
  exact ⟨⟨_,z,(d _ (SignedQuotient.change_side.mp (j _ (.inl z) x))).1⟩,
    ⟨_,z',(d _ (j _ (.inr z') w)).2⟩⟩

theorem trap_tests (w : Ready (ordinary F (rat a) (rat b))) (g : Rising F (rat a) (rat b))
    (h : Touch F a b T Z) (l : Z.L p) (r : Z.U q) :
    floorTest F a b T p ∧ ceilTest F a b T q := by
  obtain ⟨⟨X,z,d⟩,⟨Y,z',d'⟩⟩ := h _ _ l r
  obtain ⟨C,A,⟨cx,ct,f⟩,ap⟩ := high_interior w z d
  obtain ⟨D,B,⟨td,dy,j⟩,bq⟩ := low_interior w z' d'
  obtain ⟨i,ci,ti⟩ := ct
  obtain ⟨o,to',do'⟩ := td
  obtain ⟨u,pu,au⟩ := A.core.left _ ap
  obtain ⟨v,vq,bv⟩ := B.core.right _ bq
  have c : Inside a b C := ⟨fun _ l => to_left cx (z.1 _ l),
    fun _ r => to_right (show less C T from ⟨_,ci,ti⟩) (z.2.2 _ r)⟩
  have e : Inside a b D := ⟨fun _ l => to_left (show less T D from ⟨_,to',do'⟩) (z'.1 _ l),
    fun _ r => to_right dy (z'.2.2 _ r)⟩
  exact ⟨⟨u,pu,i,o,ti,to',fun V W a b _ k => pass (g _ _ _ _ c a f k ⟨_,ci,b⟩) au⟩,
    ⟨v,vq,i,o,ti,to',fun V W a _ b k => pass_right (g _ _ _ _ a e k j ⟨_,b,do'⟩) bv⟩⟩

theorem upgrade (w : Ready (ordinary F (rat a) (rat b))) (g : Rising F (rat a) (rat b))
    (h : Touch F a b T Z) : StrictDerivative F a b T Z := by
  intro k hk
  obtain ⟨l,u,vl,vu,bnd⟩ := MetricProbe.tight (RealGrid.supply Z) (RealGrid.ready Z).2 hk
  obtain ⟨lo,hi⟩ := trap_tests w g h ((RealGrid.tests Z l).1.mp vl) ((RealGrid.tests Z u).2.mp vu)
  obtain ⟨p,q,tp,tq,d⟩ := local_tests w (fun _ _ i => i) w.1 lo hi
  obtain ⟨m,hm,j⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower tp) (RealGrid.upper tq)
  refine ⟨m,hm,?_⟩
  intro X Y z x y
  obtain ⟨r,i,o⟩ := d X Y z ((RealGrid.tests X p).1.mp (j _ x).1)
    ((RealGrid.tests Y q).2.mp (j _ y).2)
  have v := bnd _ i o
  exact ⟨r,v,SignedQuotient.change_side.mp v⟩

theorem anchored_iff (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    Anchored F a b T Z ↔ StrictDerivative F a b T Z :=
  ⟨fun h => upgrade w g (touch ta tb h), fixed_center⟩

theorem touch_iff (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    Touch F a b T Z ↔ Anchored F a b T Z :=
  ⟨fun h => fixed_center (upgrade w g h),touch ta tb⟩

theorem anchored_test (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    (∃ Z, Anchored F a b T Z) ↔ Straddle F a b T := by
  constructor
  · rintro ⟨Z,h⟩
    exact necessary w g ta tb ((anchored_iff w g ta tb).mp h)
  intro h
  obtain ⟨Z,e⟩ := (exact_test w g ta tb).mpr h
  exact ⟨Z,fixed_center e⟩

#print axioms fixed_center
#print axioms touch
#print axioms trap_tests
#print axioms upgrade
#print axioms anchored_iff
#print axioms touch_iff
#print axioms anchored_test
end Stair
end Twin
end Spike.Stack
