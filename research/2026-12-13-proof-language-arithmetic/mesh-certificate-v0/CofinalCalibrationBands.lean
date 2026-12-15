import CalibrationBands
set_option autoImplicit false
namespace CofinalCalibrationBands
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
open RelationalTail (Supply)
variable {G H : Graph} {a b c d : Value}

def Tiled (G H : Graph) (c d a b : Value) :=
  ∀ x, lt a x → lt x b → ∃ t, lt x t ∧ lt t b ∧ CalibrationBands.Plan G H c d a t

/-- A temporary last band produces a genuine integral prefix before its
    right endpoint. No local boundedness at the temporary edge is needed. -/
theorem certified_prefix (gc : le c a) (hd : le d a) (g : Integrates G c b)
    (h : Supply (ordinary H d b)) {t x : Value} (tb : lt t b) (xt : lt x t)
    (p : CalibrationBands.Plan G H c d a t) :
    ∃ y, lt x y ∧ lt y t ∧ Integrates H d y := by
  obtain ⟨u,au,ut,E,D,cover,test⟩ := CalibrationBands.terminal p
  obtain ⟨hub,ds⟩ := cover
  obtain ⟨y,xy,uy,yt,node⟩ := OffsetIntegrabilityRepair.anchor_beyond ut ds xt
  have cu := Spike.Stack.transV gc au
  have du := Spike.Stack.transV hd au
  have gt := (IntrinsicNamedAddition.restrict g (refl _) (TubePatch.larger cu ut) (weak tb)).1
  have ht := CofinalEndpointSpokes.prefix_supply h (refl _) (TubePatch.larger du ut) (weak tb)
  have cal : CalibratedAnchorOffset.Calibrated
      (fun x=>∃ v : SparseCalibration.Site D u t, v.value=x ∧ SparseCalibration.Path E D u t v hub)
      G H c d u b hub.value := by
    intro x _ _ p
    obtain ⟨v,rfl,q⟩ := p
    exact SparseCalibration.path_agreement cu du gt ht test q
  have hb := TubePatch.smaller hub.right (weak tb)
  have s := CalibratedAnchorOffset.computed_supply cu du hub.left hb g h
  have tr := CalibratedAnchorOffset.converts cu du hub.left hb g h cal
  have yb := TubePatch.smaller yt (weak tb)
  exact ⟨y,xy,yt,OffsetIntegrabilityRepair.prefix_integrates du cu g h s tr uy yb node⟩

theorem restore (gc : le c a) (hd : le d a) (ab : lt a b)
    (g : Integrates G c b) (mh : FinitePrefixCalibration.Meshes H d b)
    (p : Tiled G H c d a b) (box : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H d b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  have db := TubePatch.larger hd ab
  have h : Supply (ordinary H d b) := (FinitePrefixCalibration.supply_iff db).mp mh
  have co : DensePrefixTailRepair.Cofinal H d b := by
    intro x _ xb
    obtain ⟨u,xu,au,ub⟩ : ∃ u, le x u ∧ lt a u ∧ lt u b := by
      by_cases ax : a.v*x.d<x.v*a.d
      · exact ⟨x,refl _,ax,xb⟩
      · obtain ⟨u,au,ub⟩ := CutHost.dense (CutHost.embed.mpr ab)
        have au' := CutHost.embed.mp au
        exact ⟨u,Spike.Stack.transV (order ax) (weak au'),au',CutHost.embed.mp ub⟩
    obtain ⟨t,ut,tb,plan⟩ := p u au ub
    obtain ⟨y,xy,yt,j⟩ := certified_prefix gc hd g h tb (TubePatch.larger xu ut) plan
    exact ⟨y,xy,weak (TubePatch.smaller yt (weak tb)),j⟩
  have cb := DensePrefixTailRepair.from_box
    (LocalBoundTailRepair.box db (OffsetIntegrabilityRepair.extend_left_bound (d:=d) ab box))
  have hh : Integrates H d b := ⟨h,CleanCut.cut h (DensePrefixTailRepair.cauchy co cb)⟩
  have e : TwoEndpointRepair.Interior G H a b := by
    intro x y ax xy yb
    have ay := TubePatch.smaller ax (weak xy)
    obtain ⟨t,yt,tb,plan⟩ := p y ay yb
    have gt := (IntrinsicNamedAddition.restrict g (refl _)
      (TubePatch.larger gc (TubePatch.smaller ay (weak yt))) (weak tb)).1
    have ht := (IntrinsicNamedAddition.restrict hh (refl _)
      (TubePatch.larger hd (TubePatch.smaller ay (weak yt))) (weak tb)).1
    exact CalibrationBands.agreement gc hd gt ht plan x y (weak ax) xy (weak yt)
  have ig := (IntrinsicNamedAddition.restrict g gc ab (refl _)).1
  have ih := (IntrinsicNamedAddition.restrict hh hd ab (refl _)).1
  exact ⟨hh,fun _ _ s=>TwoEndpointAgreement.represented ig ih e s⟩

theorem criterion (gc : le c a) (hd : le d a) (ab : lt a b)
    (g : Integrates G c b) (mh : FinitePrefixCalibration.Meshes H d b)
    (p : Tiled G H c d a b) :
    LocalBoundTailRepair.BoundedNear H a b ↔
      (Integrates H d b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y)) :=
  ⟨restore gc hd ab g mh p,fun h=>
    LocalBoundTailRepair.necessary (IntrinsicNamedAddition.restrict h.1 hd ab (refl _)).1⟩

#print axioms certified_prefix
#print axioms restore
#print axioms criterion
end CofinalCalibrationBands
