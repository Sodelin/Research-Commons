import DenseCalibrationComponent
set_option autoImplicit false
namespace CalibrationBands
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open NamedGraph (Agree)
open CutHost (rat Point)
open RealWindow (readings Span)
open RationalDeterminesRepresented1100 (IntervalAgreement)
variable {G H : Graph} {a b c d x y z : Value}

theorem splice (g : Integrates G a b) (h : Integrates H a b)
    (ax : le a x) (xy : lt x y) (yz : lt y z) (zb : le z b)
    (l : Agree (ordinary G x y) (ordinary H x y))
    (r : Agree (ordinary G y z) (ordinary H y z)) :
    Agree (ordinary G x z) (ordinary H x z) := by
  have ay := Spike.Stack.transV ax (weak xy)
  have yb := Spike.Stack.transV (weak yz) zb
  have xz := TubePatch.smaller xy (weak yz)
  have ls := IntrinsicNamedAddition.rational_span ax xy yb
  have rs := IntrinsicNamedAddition.rational_span ay yz zb
  have ws := IntrinsicNamedAddition.rational_span ax xz zb
  have link {u v : Value} (au : le a u) (uv : lt u v) (vb : le v b)
      (e : Agree (ordinary G u v) (ordinary H u v)) :
      Agree (readings G a b (rat u) (rat v)) (readings H a b (rat u) (rat v)) := by
    obtain ⟨gi,gq⟩ := IntrinsicNamedAddition.restrict g au uv vb
    obtain ⟨hi,hq⟩ := IntrinsicNamedAddition.restrict h au uv vb
    exact NamedGraph.trans hi.1 (NamedGraph.trans gi.1 ⟨gq.2,gq.1⟩ e) hq
  have L := FixedSorted.both (RealWindow.restriction g.1 g.2 ls).1
    (RealWindow.restriction h.1 h.2 ls).1 (link ax xy yb l)
  have R := FixedSorted.both (RealWindow.restriction g.1 g.2 rs).1
    (RealWindow.restriction h.1 h.2 rs).1 (link ay yz zb r)
  have sg := RealWindow.restriction g.1 g.2 ws
  have sh := RealWindow.restriction h.1 h.2 ws
  have w : Agree (readings G a b (rat x) (rat z)) (readings H a b (rat x) (rat z)) := by
    apply (RelationalTail.same_iff sg.1 sh.1 (MixedCriterion.law sg.2) (MixedCriterion.law sh.2)).mpr
    intro p
    refine ((RealJoin.ordinary g.1 g.2 ls rs p).1.trans ?_).trans (RealJoin.ordinary h.1 h.2 ls rs p).1.symm
    constructor
    · rintro ⟨u,v,p,q,e⟩
      exact ⟨u,v,(L u).1.mp p,(R v).1.mp q,e⟩
    · rintro ⟨u,v,p,q,e⟩
      exact ⟨u,v,(L u).1.mpr p,(R v).1.mpr q,e⟩
  have u := (IntrinsicNamedAddition.restrict g ax xz zb).2
  have v := (IntrinsicNamedAddition.restrict h ax xz zb).2
  exact NamedGraph.trans sh.1 (NamedGraph.trans sg.1 u w) ⟨v.2,v.1⟩

theorem split (g : Integrates G a b) (h : Integrates H a b) (_ac : lt a c) (_cb : lt c b)
    (l : IntervalAgreement G H a c) (r : IntervalAgreement G H c b) :
    IntervalAgreement G H a b := by
  intro x y ax xy yb
  by_cases xc : x.v*c.d<c.v*x.d
  · by_cases cy : c.v*y.d<y.v*c.d
    · exact splice g h ax xc cy yb (l x c ax xc (refl _)) (r c y (refl _) cy yb)
    · exact l x y ax xy (order cy)
  · exact r x y (order xc) xy yb

inductive Plan (G H : Graph) (c d : Value) : Value → Value → Prop
  | band {u v : Value} {E : Value → Value → Prop} {D : Value → Prop} :
      lt u v → DenseCalibrationComponent.Cover E D u v →
      SparseCalibration.EdgeTests E D G H c d u v → Plan G H c d u v
  | join {u v w : Value} : Plan G H c d u v → Plan G H c d v w → Plan G H c d u w

theorem positive (p : Plan G H c d a b) : lt a b := by
  induction p with
  | band ab _ _ => exact ab
  | join _ _ l r => exact TubePatch.smaller l (weak r)

theorem agreement (gc : le c a) (hd : le d a) (g : Integrates G c b) (h : Integrates H d b)
    (p : Plan G H c d a b) : IntervalAgreement G H a b := by
  induction p with
  | @band u v E D uv cover tests =>
    have ig := (IntrinsicNamedAddition.restrict g gc uv (refl _)).1
    have ih := (IntrinsicNamedAddition.restrict h hd uv (refl _)).1
    have mesh := (FinitePrefixCalibration.supply_iff (TubePatch.larger hd uv)).mpr h.1
    have box := LocalBoundTailRepair.necessary ih
    exact (RationalDeterminesRepresented1100.equivalent ig ih).mpr
      (DenseCalibrationComponent.recover gc hd uv g mesh cover tests box).2
  | @join u v w l r il ir =>
    have uv := positive l
    have vw := positive r
    have uw := TubePatch.smaller uv (weak vw)
    have gl := (IntrinsicNamedAddition.restrict g (refl _) (TubePatch.larger gc uv) (weak vw)).1
    have hl := (IntrinsicNamedAddition.restrict h (refl _) (TubePatch.larger hd uv) (weak vw)).1
    have gu := (IntrinsicNamedAddition.restrict g gc uw (refl _)).1
    have hu := (IntrinsicNamedAddition.restrict h hd uw (refl _)).1
    exact split gu hu uv vw (il gc hd gl hl)
      (ir (Spike.Stack.transV gc (weak uv)) (Spike.Stack.transV hd (weak uv)) g h)

theorem represented (gc : le c a) (hd : le d a) (g : Integrates G c b) (h : Integrates H d b)
    (p : Plan G H c d a b) {X Y : Point} (s : Span a b X Y) :
    Agree (readings G a b X Y) (readings H a b X Y) :=
  RationalDeterminesRepresented1100.represented_agreement
    (IntrinsicNamedAddition.restrict g gc (positive p) (refl _)).1
    (IntrinsicNamedAddition.restrict h hd (positive p) (refl _)).1 (agreement gc hd g h p) s

theorem terminal (p : Plan G H c d a b) :
    ∃ u, le a u ∧ lt u b ∧ ∃ E D,
      DenseCalibrationComponent.Cover E D u b ∧ SparseCalibration.EdgeTests E D G H c d u b := by
  induction p with
  | @band u v E D uv f e => exact ⟨u,refl _,uv,E,D,f,e⟩
  | join l _ _ ih =>
    obtain ⟨u,vu,ub,E,D,f,e⟩ := ih
    exact ⟨u,Spike.Stack.transV (weak (positive l)) vu,ub,E,D,f,e⟩

/-- No additional equality test at band seams is needed. Only the last
    dense band needs to reach the right endpoint to repair the ambient H cut. -/
theorem recover (gc : le c a) (hd : le d a) (g : Integrates G c b)
    (h : FinitePrefixCalibration.Meshes H d b) (p : Plan G H c d a b)
    (box : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H d b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  obtain ⟨u,au,ub,E,D,q,e⟩ := terminal p
  have box' : LocalBoundTailRepair.BoundedNear H u b := by
    obtain ⟨l,w,m,hm,p⟩ := box
    exact ⟨l,w,m,hm,fun t v ut tb tag near=>p t v (Spike.Stack.transV au ut) tb tag near⟩
  have part := DenseCalibrationComponent.recover (Spike.Stack.transV gc au)
    (Spike.Stack.transV hd au) ub g h q e box'
  exact ⟨part.1,fun _ _ s=>represented gc hd g part.1 p s⟩

#print axioms terminal
#print axioms recover
#print axioms splice
#print axioms split
#print axioms agreement
#print axioms represented
end CalibrationBands
