import PrefixDeterminesIntegral
set_option autoImplicit false
namespace DensePrefixes
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutHost (Point rat)
open RealWindow (Span readings)
open RelationalTail (Supply Cauchy Late lower_cutoff)
open NamedGraph (Agree)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open MixedMesh (stage)
open NamedWindowTransfer (restrict projected)
open NamedCompletedSeams (completed Anchor)
variable {a b x y : Value} {Y : Point} {G H : Graph} {D : Value → Prop}

def DenseSites (D : Value → Prop) (a b : Value) :=
  ∀ t p q, le a t → le t b → lt p t → lt t q →
    ∃ z, le a z ∧ le z b ∧ lt p z ∧ lt z q ∧ D z

def Tested (D : Value → Prop) (G H : Graph) (a b : Value) :=
  ∀ y, lt a y → le y b → D y → Agree (ordinary G a y) (ordinary H a y)

theorem probe (d : Dense G a b) (h : DenseSites D a b)
    (s : Span a b (rat a) Y) (n : Nat) :
    ∃ z, Late (restrict a b Y) n z ∧ lt a z ∧ le z b ∧ D z := by
  obtain ⟨_,l,u,yl,yu,fine,_,_⟩ := ClosureTag.exists_estimate Y (positive n)
  obtain ⟨p,ap,yp⟩ := s.2.1
  obtain ⟨q,lq,pq,yq⟩ :
      ∃ q, le l q ∧ le p q ∧ Y.L q := by
    by_cases t : l.v*p.d<p.v*l.d
    · exact ⟨p,weak t,refl _,yp⟩
    · exact ⟨l,refl _,order t,yl⟩
  obtain ⟨i,lo⟩ := RealGrid.left yq
  obtain ⟨j,hi⟩ := RealGrid.right yu
  obtain ⟨_,sr⟩ := NamedWindowTransfer.restricted_supply d s
  obtain ⟨v,lv⟩ := sr (i+j)
  have va : le a v := by obtain ⟨_,_,_,b⟩ := lv;exact b.1
  have vb : le v b := by obtain ⟨_,_,_,b⟩ := lv;exact b.2
  obtain ⟨z,az,zb,qz,zu,dz⟩ := h v q u va vb (lo _ (lower_cutoff (Nat.le_add_right i j) (projected lv)))
    (hi _ (lower_cutoff (Nat.le_add_left j i) (projected lv)))
  have est : RealGrid.guess Y n z := ⟨l,u,yl,yu,fine,
    Spike.Stack.transV lq (weak qz),weak zu⟩
  exact ⟨z,⟨n,Nat.le_refl _,est,az,zb⟩,
    TubePatch.smaller ap (Spike.Stack.transV pq (weak qz)),zb,dz⟩

private theorem common_anchor {L R : RelationalTail.Family} (s : Supply L) (c : Cauchy L)
    (p : Agree L R) (j : Int) (hj : 0<j) : ∃ w, Anchor j L w ∧ Anchor j R w := by
  obtain ⟨n,f⟩ := c j hj
  obtain ⟨m,g⟩ := NamedContinuity.close_of_agree p hj
  obtain ⟨w,h⟩ := s (n+m)
  have a := lower_cutoff (Nat.le_add_right n m) h
  have b := lower_cutoff (Nat.le_add_left m n) h
  exact ⟨w,⟨n,fun z z'=>⟨f z w z' a,f w z a z'⟩⟩,⟨m,fun z z'=>g w z b z'⟩⟩

theorem same_represented_prefix (g : Integrates G a b) (h : Integrates H a b)
    (d : DenseSites D a b) (p : Tested D G H a b) (s : Span a b (rat a) Y) :
    Agree (readings G a b (rat a) Y) (readings H a b (rat a) Y) := by
  have sg := IntrinsicNamedAddition.self_supplied g
  have sh := IntrinsicNamedAddition.self_supplied h
  have eg := IntrinsicNamedAddition.self_exact g
  have eh := IntrinsicNamedAddition.self_exact h
  have gl := NamedCompletedSeams.supply g eg sg s
  have hl := NamedCompletedSeams.supply h eh sh s
  have cg := NamedCompletedSeams.cauchy g eg sg s
  have ch := NamedCompletedSeams.cauchy h eh sh s
  have eq : Agree (completed a b (rat a) Y (ordinary G)) (completed a b (rat a) Y (ordinary H)) := by
    apply (RelationalTail.same_iff gl hl cg ch).mpr
    apply JoinAudit.exact_enough gl hl cg ch
    intro n
    obtain ⟨z,lz,az,zb,dz⟩ := probe (OrdinaryTag.supply.mp g.1).2 d s n
    have t := IntrinsicNamedAddition.restrict g (refl _) az zb
    obtain ⟨w,ag,ah⟩ := common_anchor t.1.1 (MixedCriterion.law t.1.2) (p z az zb dz) (stage n) (positive n)
    have ab := (OrdinaryTag.supply.mp g.1).1
    have la := NamedWindowTransfer.from_late (RealGrid.fixed a n) ⟨refl _,weak ab⟩
    exact ⟨w,w,⟨n,Nat.le_refl _,a,z,la,lz,az,ag⟩,⟨n,Nat.le_refl _,a,z,la,lz,az,ah⟩,rfl⟩
  have v := NamedCompletedSeams.agreement g eg sg s
  have w := NamedCompletedSeams.agreement h eh sh s
  exact NamedGraph.trans hl (NamedGraph.trans gl v eq) ⟨w.2,w.1⟩

theorem extends_prefix (g : Integrates G a b) (h : Integrates H a b)
    (d : DenseSites D a b) (p : Tested D G H a b) : PrefixDeterminesIntegral.Prefix G H a b := by
  intro y ay yb
  have s := IntrinsicNamedAddition.rational_span (refl _) ay yb
  have v := (IntrinsicNamedAddition.restrict g (refl _) ay yb).2
  have w := (IntrinsicNamedAddition.restrict h (refl _) ay yb).2
  exact NamedGraph.trans (RealWindow.restriction h.1 h.2 s).1
    (NamedGraph.trans (RealWindow.restriction g.1 g.2 s).1 v
      (same_represented_prefix g h d p s)) ⟨w.2,w.1⟩

theorem all_represented (g : Integrates G a b) (h : Integrates H a b)
    (d : DenseSites D a b) (p : Tested D G H a b) {X Y : Point}
    (s : Span a b X Y) : Agree (readings G a b X Y) (readings H a b X Y) :=
  (PrefixDeterminesIntegral.iff_represented g h).mp (extends_prefix g h d p) X Y s

#print axioms probe
#print axioms same_represented_prefix
#print axioms extends_prefix
#print axioms all_represented
end DensePrefixes
