import SpikeSides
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

-- Anchor receipts can be obtained beyond *any* given starting point.
theorem after_left (h : FromLeft F a b T Z) (z : Span a b X T)
    (l : Z.L p) (r : Z.U q) :
    ∃ V, Span a b V T ∧ less X V ∧ Lower (slope F a b V T) p ∧ Upper (slope F a b V T) q := by
  obtain ⟨k,hk,d⟩ := MetricChart.slack (RealGrid.supply Z) (RealGrid.lower l) (RealGrid.upper r)
  obtain ⟨m,hm,j⟩ := h _ hk
  obtain ⟨i,o,c,e,y⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 hm
  have ti := (RealGrid.tests T i).1.mp c
  have to' := (RealGrid.tests T o).2.mp e
  obtain ⟨u,v,xu,iu,uv,_,tv⟩ := slit z.2.1 (last z.2.1) ti to'
  have f := CutHost.left.mpr tv
  have xv : less X (rat v) := ⟨u,xu,uv⟩
  have z' : Span a b (rat v) T := ⟨fun _ r => to_left xv (z.1 _ r),f,z.2.2⟩
  have x : Close m (guess T) (guess (rat v)) := y _
    (RealGrid.lower (X:=rat v) (TubePatch.larger iu uv)) (RealGrid.upper (to_right f to'))
  exact ⟨_,z',xv,d _ (SignedQuotient.change_side.mp (j _ z' x))⟩

theorem before_right (h : FromRight F a b T Z) (z : Span a b T Y)
    (l : Z.L p) (r : Z.U q) :
    ∃ V, Span a b T V ∧ less V Y ∧ Lower (slope F a b T V) p ∧ Upper (slope F a b T V) q := by
  obtain ⟨k,hk,d⟩ := MetricChart.slack (RealGrid.supply Z) (RealGrid.lower l) (RealGrid.upper r)
  obtain ⟨m,hm,j⟩ := h _ hk
  obtain ⟨i,o,c,e,y⟩ := MetricProbe.tight (RealGrid.supply T) (RealGrid.ready T).2 hm
  have ti := (RealGrid.tests T i).1.mp c
  have to' := (RealGrid.tests T o).2.mp e
  obtain ⟨s,t,ts,_,st,to'',yt⟩ := slit z.2.1 (first z.2.1) ti to'
  have f := CutHost.right.mpr ts
  have sy : less (rat s) Y := ⟨t,st,yt⟩
  have z' : Span a b T (rat s) := ⟨z.1,f,fun _ r => to_right sy (z.2.2 _ r)⟩
  have x : Close m (guess T) (guess (rat s)) := y _
    (RealGrid.lower (to_left f ti)) (RealGrid.upper (X:=rat s) (TubePatch.smaller st to''))
  exact ⟨_,z',sy,d _ (j _ z' x)⟩

theorem left_tests (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (h : FromLeft F a b T Z) (p : Value) : LeftRead F a b T p ↔ Z.L p := by
  obtain ⟨Y,B,y,ty,j⟩ := (banks w ta tb).2
  constructor
  · rintro ⟨X,A,x,xt,f,ap⟩
    obtain ⟨q,pq,aq⟩ := A.core.left _ ap
    apply (Z.core.locate _ _ pq).resolve_right
    intro r
    obtain ⟨_,l⟩ := Z.left
    have z : Span a b X T := ⟨x.1,xt,fun _ i => to_right ty (y.2 _ i)⟩
    obtain ⟨V,v,xv,_,u⟩ := after_left h z l r
    have t := (fence w g x y f j v (CutHost.asymm xv) (CutHost.asymm ty)).1
    exact RelationalTail.disjoint t.hi.1 (RelationalTail.lower_transfer t.lo.1 t.bound (RealGrid.lower aq)) u
  intro l
  obtain ⟨_,r⟩ := Z.right
  have z : Span a b (rat a) T := ⟨fun _ t => t,CutHost.left.mpr ta,
    fun _ t => CutAudit.up T.core (weak t) tb⟩
  obtain ⟨V,v,_,i,_⟩ := after_left h z l r
  exact (left_mean w g ta tb).mpr ⟨_,v,i⟩

theorem right_tests (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (h : FromRight F a b T Z) (q : Value) : RightRead F a b T q ↔ Z.U q := by
  obtain ⟨X,A,x,xt,f⟩ := (banks w ta tb).1
  constructor
  · rintro ⟨Y,B,y,ty,j,bq⟩
    obtain ⟨p,pq,bp⟩ := B.core.right _ bq
    apply (Z.core.locate _ _ pq).resolve_left
    intro l
    obtain ⟨_,r⟩ := Z.right
    have z : Span a b T Y := ⟨fun _ i => to_left xt (x.1 _ i),ty,y.2⟩
    obtain ⟨V,v,vy,i,_⟩ := before_right h z l r
    have t := (fence w g x y f j v (CutHost.asymm xt) (CutHost.asymm vy)).2
    exact RelationalTail.disjoint t.lo.1 i (Dom.upper t (RealGrid.upper bp))
  intro r
  obtain ⟨_,l⟩ := Z.left
  have z : Span a b T (rat b) := ⟨fun _ t => CutAudit.down T.core (weak t) ta,
    CutHost.right.mpr tb,fun _ t => t⟩
  obtain ⟨V,v,_,_,i⟩ := before_right h z l r
  exact (right_mean w g ta tb).mpr ⟨_,v,i⟩

theorem left_cost (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    SearchL F a b T ↔ ∃ Z, FromLeft F a b T Z := by
  constructor
  · intro d
    exact ⟨incoming w g ta tb d,from_left w g ta tb (fun _ => Iff.rfl)⟩
  rintro ⟨Z,h⟩ p q e
  have d := left_tests w g ta tb h
  exact (Z.core.locate _ _ e).imp (d p).mpr (fun u i => Z.core.apart q ((d q).mp i) u)

theorem right_cost (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b) :
    SearchR F a b T ↔ ∃ Z, FromRight F a b T Z := by
  constructor
  · intro d
    exact ⟨outgoing w g ta tb d,from_right w g ta tb (fun _ => Iff.rfl)⟩
  rintro ⟨Z,h⟩ p q e
  have d := right_tests w g ta tb h
  exact (Z.core.locate _ _ e).imp (fun l i => Z.core.apart p l ((d p).mp i)) (d q).mpr

-- A positively witnessed rational interval missed by both tests.
def Jump (F : Data) (a b : Value) (T : Point) :=
  ∃ p q, lt p q ∧ ¬LeftRead F a b T p ∧ ¬RightRead F a b T q

theorem jump_blocks (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (h : Jump F a b T) : ¬∃ Z, Anchored F a b T Z := by
  obtain ⟨p,q,e,f,j⟩ := h
  exact fun t => ((located_iff w g ta tb).mpr t p q e).elim f j

theorem jump_iff (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (l : FromLeft F a b T X) (r : FromRight F a b T Y) :
    Jump F a b T ↔ less X Y := by
  have x := left_tests w g ta tb l
  have y := right_tests w g ta tb r
  constructor
  · rintro ⟨p,q,e,f,h⟩
    obtain ⟨m,pm,mq⟩ := (rat q).core.left _ e
    exact ⟨m,(X.core.locate _ _ pm).resolve_left (fun t => f ((x _).mpr t)),
      (Y.core.locate _ _ mq).resolve_right (fun t => h ((y _).mpr t))⟩
  rintro ⟨p,xp,yp⟩
  obtain ⟨q,pq,yq⟩ := Y.core.left _ yp
  exact ⟨p,q,pq,fun e => X.core.apart p ((x _).mp e) xp,
    fun e => Y.core.apart q yq ((y _).mp e)⟩

-- Only once both sides have been located can absence of a positive
-- gap be promoted to positive evidence of a common derivative.
theorem no_jump (w : Ready (ordinary F (rat a) (rat b)))
    (g : Rising F (rat a) (rat b)) (ta : T.L a) (tb : T.U b)
    (l : FromLeft F a b T X) (r : FromRight F a b T Y) :
    (¬Jump F a b T) ↔ Anchored F a b T X ∧ CutHost.Same X Y := by
  constructor
  · intro j
    have x := left_tests w g ta tb l
    have y := right_tests w g ta tb r
    have e : CutHost.Same X Y := by
      apply CutHost.tight (fun k => j ((jump_iff w g ta tb l r).mpr k))
      rintro ⟨p,yp,xp⟩
      exact noLt (refl _) (separate_reads g ((x _).mpr xp) ((y _).mpr yp))
    exact ⟨(read_iff w g ta tb).mp (fun p => ⟨x p,(y p).trans (e p).2.symm⟩),e⟩
  exact fun h j => jump_blocks w g ta tb j ⟨X,h.1⟩

#print axioms jump_blocks
#print axioms jump_iff
#print axioms no_jump
#print axioms after_left
#print axioms before_right
#print axioms left_tests
#print axioms right_tests
#print axioms left_cost
#print axioms right_cost
end Stair
end Twin
end Spike.Stack
