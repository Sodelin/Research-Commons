import CofinalCalibrationBands
import SplitBandSeparation
set_option autoImplicit false
namespace IntervalLocalTiles
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open RelationalTail (Supply)
open NamedGraph (Agree)
open CutHost (Point)
open RealWindow (readings Span)
open OrientedCut (neg)
variable {G H : Graph} {a b : Value}

def Covered (G H : Graph) (a b : Value) :=
  ∀ x y, lt a x → lt x y → lt y b →
    ∃ c d u v, le a c ∧ le a d ∧ le c u ∧ le d u ∧ le u x ∧ lt y v ∧ lt v b ∧
      CalibrationBands.Plan G H c d u v

theorem local_integrals (g : Integrates G a b) (h : Supply (ordinary H a b))
    (p : Covered G H a b) :
    ∀ x y, lt a x → lt x y → lt y b → Integrates H x y := by
  intro x y ax xy yb
  obtain ⟨c,d,u,v,ac,ad,cu,du,ux,yv,vb,plan⟩ := p x y ax xy yb
  have cy := TubePatch.larger (Spike.Stack.transV cu ux) xy
  have dv := TubePatch.larger du (CalibrationBands.positive plan)
  have gc := (IntrinsicNamedAddition.restrict g ac (TubePatch.smaller cy (weak yb)) (refl _)).1
  have hs := CofinalEndpointSpokes.prefix_supply h ad (TubePatch.smaller dv (weak vb)) (refl _)
  obtain ⟨t,yt,tv,good⟩ := CofinalCalibrationBands.certified_prefix cu du gc hs vb yv plan
  exact (IntrinsicNamedAddition.restrict good (Spike.Stack.transV du ux) xy (weak yt)).1

theorem integrable_from_interior (ab : lt a b) (h : Supply (ordinary H a b))
    (i : ∀ x y, lt a x → lt x y → lt y b → Integrates H x y)
    (l : TwoEndpointRepair.LeftBound H a b) (r : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H a b := by
  have left (c : Value) (ac : lt a c) (cb : lt c b) : Integrates H a c := by
    have sl := CofinalEndpointSpokes.prefix_supply h (refl _) ac (weak cb)
    have q : TwoEndpointRepair.LeftBound H a c := by
      obtain ⟨l,u,m,hm,f⟩ := l
      exact ⟨l,u,m,hm,fun t v at' tc ht e=>f t v at' (Spike.Stack.transV tc (weak cb)) ht e⟩
    have cf : DensePrefixTailRepair.Cofinal (TwoEndpointRepair.flip H) (neg c) (neg a) := by
      intro z cz za
      obtain ⟨t,zt,ta⟩ := CutHost.dense (CutHost.embed.mpr za)
      have tz := CutHost.embed.mp zt
      have aa := CutHost.embed.mp ta
      have l₁ : lt a (neg t) := TwoEndpointRepair.strict_flip.mp
        (show lt (neg (neg t)) (neg a) from (OrientedCut.involution t).symm ▸ aa)
      have l₂ : lt (neg t) c := TwoEndpointRepair.strict_flip.mp
        (show lt (neg c) (neg (neg t)) from (OrientedCut.involution t).symm ▸ TubePatch.smaller cz (weak tz))
      have it := TwoEndpointRepair.flip_integrates (i (neg t) c l₁ l₂ cb)
      rw [OrientedCut.involution] at it
      exact ⟨t,tz,weak aa,it⟩
    have f := DensePrefixTailRepair.cauchy cf
      (DensePrefixTailRepair.from_box (LocalBoundTailRepair.box (TwoEndpointRepair.strict_flip.mpr ac)
        (TwoEndpointRepair.left_flip q)))
    exact ⟨sl,CleanCut.cut sl (TwoEndpointRepair.flip_cauchy.mpr f)⟩
  have cf : DensePrefixTailRepair.Cofinal H a b := by
    intro x ax xb
    obtain ⟨y,p,q⟩ := CutHost.dense (CutHost.embed.mpr xb)
    have xy := CutHost.embed.mp p
    have yb := CutHost.embed.mp q
    exact ⟨y,xy,weak yb,left y (TubePatch.smaller ax (weak xy)) yb⟩
  exact ⟨h,CleanCut.cut h (DensePrefixTailRepair.cauchy cf
    (DensePrefixTailRepair.from_box (LocalBoundTailRepair.box ab r)))⟩

theorem restore (g : Integrates G a b) (h : Supply (ordinary H a b))
    (p : Covered G H a b) (l : TwoEndpointRepair.LeftBound H a b)
    (r : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H a b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) := by
  have ab := (OrdinaryTag.supply.mp g.1).1
  have hh := integrable_from_interior ab h (local_integrals g h p) l r
  have all : TwoEndpointRepair.Interior G H a b := by
    intro x y ax xy yb
    obtain ⟨c,d,u,v,ac,ad,cu,du,ux,yv,vb,plan⟩ := p x y ax xy yb
    have uv := CalibrationBands.positive plan
    have gc := (IntrinsicNamedAddition.restrict g ac (TubePatch.larger cu uv) (weak vb)).1
    have hc := (IntrinsicNamedAddition.restrict hh ad (TubePatch.larger du uv) (weak vb)).1
    exact CalibrationBands.agreement cu du gc hc plan x y ux xy (weak yv)
  exact ⟨hh,fun _ _ s=>TwoEndpointAgreement.represented g hh all s⟩

theorem cover_of_agree (g : Integrates G a b) (h : Integrates H a b)
    (e : RationalDeterminesRepresented1100.IntervalAgreement G H a b) : Covered G H a b := by
  intro x y ax xy yb
  obtain ⟨v,l,r⟩ := CutHost.dense (CutHost.embed.mpr yb)
  have yv := CutHost.embed.mp l
  have vb := CutHost.embed.mp r
  have xv := TubePatch.smaller xy (weak yv)
  obtain ⟨L,R⟩ := SplitBandSeparation.band_covers ax xv
  have l : SparseCalibration.EdgeTests (SplitBandSeparation.same_side x) SplitBandSeparation.every G H a a a x := by
    intro u v _
    exact CalibrationCharacterization.necessity (D:=SplitBandSeparation.every) (refl _) (refl _) v.left
      (TubePatch.smaller v.right (Spike.Stack.transV (weak xv) (weak vb))) g h e u.value u.left
      (TubePatch.smaller u.right (Spike.Stack.transV (weak xv) (weak vb))) True.intro
  have r : SparseCalibration.EdgeTests (SplitBandSeparation.same_side x) SplitBandSeparation.every G H a a x v := by
    intro u z _
    exact CalibrationCharacterization.necessity (D:=SplitBandSeparation.every) (refl _) (refl _)
      (TubePatch.smaller ax (weak z.left)) (TubePatch.smaller z.right (weak vb)) g h e u.value
      (TubePatch.smaller ax (weak u.left)) (TubePatch.smaller u.right (weak vb)) True.intro
  exact ⟨a,a,a,v,refl _,refl _,refl _,refl _,weak ax,yv,vb,.join (.band ax L l) (.band xv R r)⟩

theorem criterion (g : Integrates G a b) (h : Supply (ordinary H a b)) :
    (Covered G H a b ∧ TwoEndpointRepair.LeftBound H a b ∧ LocalBoundTailRepair.BoundedNear H a b) ↔
    (Integrates H a b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y)) := by
  constructor
  · rintro ⟨p,l,r⟩
    exact restore g h p l r
  · rintro ⟨hh,e⟩
    obtain ⟨l,u,f⟩ := OrdinaryTag.bounded hh.1 (MixedCriterion.law hh.2)
    exact ⟨cover_of_agree g hh ((RationalDeterminesRepresented1100.equivalent g hh).mpr e),
      ⟨l,u,1,positive 0,fun t v at' tb tag _=>f t v at' tb tag⟩,LocalBoundTailRepair.necessary hh⟩

#print axioms cover_of_agree
#print axioms criterion
#print axioms local_integrals
#print axioms integrable_from_interior
#print axioms restore
end IntervalLocalTiles
