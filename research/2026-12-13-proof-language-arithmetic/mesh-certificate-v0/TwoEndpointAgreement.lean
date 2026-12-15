import TwoEndpointRepair
set_option autoImplicit false
namespace TwoEndpointAgreement
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open CutHost (Point)
open RealWindow (Span readings)
open RelationalTail (Supply Late lower_cutoff)
open NamedWindowTransfer (restrict projected)
open NamedCompletedSeams (completed Anchor)
open NamedGraph (Agree)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open MixedMesh (stage)
variable {a b : Value} {X Y : Point} {G H : Graph}

theorem strict_probe (ab : lt a b) {T : Point}
    (s : Supply (restrict a b T)) (n : Nat) :
    ∃ z, Late (restrict a b T) n z ∧ lt a z ∧ lt z b := by
  obtain ⟨_,l,u,tl,tu,fine,_,_⟩ := ClosureTag.exists_estimate T (positive n)
  obtain ⟨i,f⟩ := RealGrid.left tl
  obtain ⟨j,g⟩ := RealGrid.right tu
  obtain ⟨v,p⟩ := s (i+j)
  have lv := f _ (lower_cutoff (Nat.le_add_right i j) (projected p))
  have vu := g _ (lower_cutoff (Nat.le_add_left j i) (projected p))
  have ⟨av,vb⟩ : le a v ∧ le v b := by obtain ⟨_,_,_,h⟩ := p; exact h
  obtain ⟨l',ll,al,lu,lb⟩ : ∃ l', le l l' ∧ le a l' ∧ lt l' u ∧ lt l' b := by
    by_cases z : l.v*a.d<a.v*l.d
    · exact ⟨a,weak z,refl _,TubePatch.larger av vu,ab⟩
    · exact ⟨l,refl _,order z,TubePatch.smaller lv (weak vu),TubePatch.smaller lv vb⟩
  obtain ⟨u',uu,ub,lu'⟩ : ∃ u', le u' u ∧ le u' b ∧ lt l' u' := by
    by_cases z : b.v*u.d<u.v*b.d
    · exact ⟨b,weak z,refl _,lb⟩
    · exact ⟨u,refl _,order z,lu⟩
  obtain ⟨z,lz,zu⟩ := CutHost.dense (CutHost.embed.mpr lu')
  have lz' := TubePatch.larger ll (CutHost.embed.mp lz)
  have zu' := TubePatch.smaller (CutHost.embed.mp zu) uu
  have az := TubePatch.larger al (CutHost.embed.mp lz)
  have zb := TubePatch.smaller (CutHost.embed.mp zu) ub
  exact ⟨z,⟨n,Nat.le_refl _,⟨l,u,tl,tu,fine,weak lz',weak zu'⟩,weak az,weak zb⟩,az,zb⟩

theorem represented (g : Integrates G a b) (h : Integrates H a b)
    (e : TwoEndpointRepair.Interior G H a b) (s : Span a b X Y) :
    Agree (readings G a b X Y) (readings H a b X Y) := by
  have sg := IntrinsicNamedAddition.self_supplied g
  have sh := IntrinsicNamedAddition.self_supplied h
  have eg := IntrinsicNamedAddition.self_exact g
  have eh := IntrinsicNamedAddition.self_exact h
  have gl := NamedCompletedSeams.supply g eg sg s
  have hl := NamedCompletedSeams.supply h eh sh s
  have cg := NamedCompletedSeams.cauchy g eg sg s
  have ch := NamedCompletedSeams.cauchy h eh sh s
  have eq : Agree (completed a b X Y (ordinary G)) (completed a b X Y (ordinary H)) := by
    apply (RelationalTail.same_iff gl hl cg ch).mpr
    apply JoinAudit.exact_enough gl hl cg ch
    intro n
    obtain ⟨u,xu,uy⟩ := s.2.1
    obtain ⟨i,lo⟩ := RealGrid.right xu
    obtain ⟨j,hi⟩ := RealGrid.left uy
    obtain ⟨xl,yl⟩ := NamedWindowTransfer.restricted_supply (OrdinaryTag.supply.mp g.1).2 s
    let m := n+(i+j)
    have ab := (OrdinaryTag.supply.mp g.1).1
    obtain ⟨x,xm,ax,_⟩ := strict_probe ab xl m
    obtain ⟨y,ym,_,yb⟩ := strict_probe ab yl m
    have im := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_left (i+j) n)
    have jm := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_left (i+j) n)
    have xy := TubePatch.smaller (lo _ (lower_cutoff im (projected xm)))
      (weak (hi _ (lower_cutoff jm (projected ym))))
    have p := e x y ax xy yb
    have g' := (IntrinsicNamedAddition.restrict g (weak ax) xy (weak yb)).1
    obtain ⟨k,f⟩ := MixedCriterion.law g'.2 (stage n) (positive n)
    obtain ⟨r,c⟩ := NamedContinuity.close_of_agree p (positive n)
    obtain ⟨w,lw⟩ := g'.1 (k+r)
    have kw := lower_cutoff (Nat.le_add_right k r) lw
    have rw' := lower_cutoff (Nat.le_add_left r k) lw
    have xq := lower_cutoff (Nat.le_add_right n (i+j)) xm
    have yq := lower_cutoff (Nat.le_add_right n (i+j)) ym
    exact ⟨w,w,⟨n,Nat.le_refl _,x,y,xq,yq,xy,k,fun v l=>⟨f v w l kw,f w v kw l⟩⟩,
      ⟨n,Nat.le_refl _,x,y,xq,yq,xy,r,fun v l=>c w v rw' l⟩,rfl⟩
  have p := NamedCompletedSeams.agreement g eg sg s
  have q := NamedCompletedSeams.agreement h eh sh s
  exact NamedGraph.trans hl (NamedGraph.trans gl p eq) ⟨q.2,q.1⟩

theorem repair_and_agree (g : Integrates G a b) (s : Supply (ordinary H a b))
    (e : TwoEndpointRepair.Interior G H a b) (l : TwoEndpointRepair.LeftBound H a b)
    (r : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H a b ∧ ∀ X Y, Span a b X Y → Agree (readings G a b X Y) (readings H a b X Y) :=
  let h := TwoEndpointRepair.restore g s e l r
  ⟨h,fun _ _ s=>represented g h e s⟩

#print axioms strict_probe
#print axioms represented
#print axioms repair_and_agree
end TwoEndpointAgreement
