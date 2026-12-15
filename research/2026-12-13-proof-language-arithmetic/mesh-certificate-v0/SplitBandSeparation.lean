import CalibrationBands
set_option autoImplicit false
namespace SplitBandSeparation
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open OrdinaryFreeSeam (Integrates)
open SparseCalibration (Site Path)
variable {G : Graph} {a b c : Value}

def every (_ : Value) := True
def same_side (c x y : Value) := lt x c ↔ lt y c

private theorem open_dense (ab : lt a b) : DensePrefixes.DenseSites (fun x=>lt a x ∧ lt x b) a b := by
  intro t p q at' tb pt tq
  obtain ⟨l,al,pl,lq,lb⟩ : ∃ l, le a l ∧ le p l ∧ lt l q ∧ lt l b := by
    by_cases e : p.v*a.d<a.v*p.d
    · exact ⟨a,refl _,weak e,TubePatch.larger at' tq,ab⟩
    · exact ⟨p,order e,refl _,TubePatch.smaller pt (weak tq),TubePatch.smaller pt tb⟩
  obtain ⟨u,uq,ub,lu⟩ : ∃ u, le u q ∧ le u b ∧ lt l u := by
    by_cases e : b.v*q.d<q.v*b.d
    · exact ⟨b,weak e,refl _,lb⟩
    · exact ⟨q,refl _,order e,lq⟩
  obtain ⟨w,lw,wu⟩ := CutHost.dense (CutHost.embed.mpr lu)
  have p := CutHost.embed.mp lw
  have q := CutHost.embed.mp wu
  have aw := TubePatch.larger al p
  have wb := TubePatch.smaller q ub
  exact ⟨w,weak aw,weak wb,TubePatch.larger pl p,TubePatch.smaller q uq,aw,wb⟩

theorem path_side {x y : Site every a b} (h : Path (same_side c) every a b x y) :
    lt x.value c ↔ lt y.value c := by
  induction h with
  | edge h => exact h.elim id Iff.symm
  | step _ h ih => exact ih.trans (h.elim id Iff.symm)

theorem no_global (ac : lt a c) (cb : lt c b) :
    ¬DenseCalibrationComponent.Cover (same_side c) every a b := by
  rintro ⟨s,d⟩
  by_cases h : s.value.v*c.d<c.v*s.value.d
  · obtain ⟨t,l,r⟩ := CutHost.dense (CutHost.embed.mpr cb)
    have ct := CutHost.embed.mp l
    have tb := CutHost.embed.mp r
    obtain ⟨u,_,_,cu,_,v,e,p⟩ := d t c b (weak (TubePatch.smaller ac (weak ct))) (weak tb) ct tb
    exact noLt (weak cu) (e ▸ (path_side p).mpr h)
  · obtain ⟨t,l,r⟩ := CutHost.dense (CutHost.embed.mpr ac)
    have at' := CutHost.embed.mp l
    have tc := CutHost.embed.mp r
    obtain ⟨u,_,_,_,uc,v,e,p⟩ := d t a c (weak at') (weak (TubePatch.smaller tc (weak cb))) at' tc
    exact h ((path_side p).mp (e.symm ▸ uc))

theorem band_covers (ac : lt a c) (cb : lt c b) :
    DenseCalibrationComponent.Cover (same_side c) every a c ∧
    DenseCalibrationComponent.Cover (same_side c) every c b := by
  constructor
  · obtain ⟨p⟩ := SparseCalibration.inhabited ac (fun t _ _ a b l r=>⟨t,a,b,l,r,True.intro⟩)
    refine ⟨p,?_⟩
    intro t l u at' tc lt' tu
    obtain ⟨z,az,zc,lz,zu,az',zc'⟩ := open_dense ac t l u at' tc lt' tu
    exact ⟨z,az,zc,lz,zu,⟨z,az',zc',True.intro⟩,rfl,
      .edge (.inl ⟨fun _=>p.right,fun _=>zc'⟩)⟩
  · obtain ⟨p⟩ := SparseCalibration.inhabited cb (fun t _ _ a b l r=>⟨t,a,b,l,r,True.intro⟩)
    refine ⟨p,?_⟩
    intro t l u ct tb lt' tu
    obtain ⟨z,cz,zb,lz,zu,cz',zb'⟩ := open_dense cb t l u ct tb lt' tu
    exact ⟨z,cz,zb,lz,zu,⟨z,cz',zb',True.intro⟩,rfl,
      .edge (.inl ⟨fun h=>False.elim (noLt (weak cz') h),fun h=>False.elim (noLt (weak p.left) h)⟩)⟩

theorem strict_separation (g : Integrates G a b) (ac : lt a c) (cb : lt c b) :
    CalibrationBands.Plan G G a a a b ∧ ¬DenseCalibrationComponent.Cover (same_side c) every a b := by
  obtain ⟨L,R⟩ := band_covers ac cb
  have all : RationalDeterminesRepresented1100.IntervalAgreement G G a b := by
    intro x y ax xy yb
    have z := MixedCriterion.law (IntrinsicNamedAddition.restrict g ax xy yb).1.2
    exact ⟨z,z⟩
  have l : SparseCalibration.EdgeTests (same_side c) every G G a a a c := by
    intro x y _
    exact CalibrationCharacterization.necessity (D:=every) (refl _) (refl _) y.left
      (TubePatch.smaller y.right (weak cb)) g g all x.value x.left
      (TubePatch.smaller x.right (weak cb)) True.intro
  have r : SparseCalibration.EdgeTests (same_side c) every G G a a c b := by
    intro x y _
    exact CalibrationCharacterization.necessity (D:=every) (refl _) (refl _) (TubePatch.smaller ac (weak y.left))
      y.right g g all x.value (TubePatch.smaller ac (weak x.left)) x.right True.intro
  exact ⟨.join (.band ac L l) (.band cb R r),no_global ac cb⟩

#print axioms strict_separation
#print axioms no_global
#print axioms band_covers
end SplitBandSeparation
