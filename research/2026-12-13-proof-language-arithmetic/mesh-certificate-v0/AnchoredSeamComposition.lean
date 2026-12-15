import NamedCompletedSeams
set_option autoImplicit false
namespace AnchoredSeamComposition
open ModulusZone (Value)
open RationalDensity (Graph Dense)
open CutHost (Point)
open RealWindow (Span)
open RelationalTail (Family Late Cauchy Supply lower_cutoff)
open NamedWindowTransfer (restrict projected)
open NamedCompletedSeams (completed Exact Supplied Anchor)
open NamedGraph (Agree)
open PiecewiseMesh (pair assemble)
open EndpointMotion (add)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open MixedMesh (stage)
open MovingWindow (Near)
variable {a b : Value} {X Y Z : Point} {G H K : Graph}
variable {L R W : Value → Value → Family}

def Adds (a b : Value) (L R W : Value → Value → Family) :=
  ∀ x y z, le a x → lt x y → lt y z → le z b →
    Agree (pair (L x y) (R y z)) (W x z)

theorem triple (d : Dense G a b) (l : Span a b X Y) (r : Span a b Y Z) (n : Nat) :
    ∃ x y z, Late (restrict a b X) n x ∧ Late (restrict a b Y) n y ∧
      Late (restrict a b Z) n z ∧ le a x ∧ lt x y ∧ lt y z ∧ le z b := by
  obtain ⟨p,xp,py⟩ := l.2.1
  obtain ⟨q,yq,qz⟩ := r.2.1
  obtain ⟨a',pa⟩ := RealGrid.right xp
  obtain ⟨b',pb⟩ := RealGrid.left py
  obtain ⟨c',pc⟩ := RealGrid.right yq
  obtain ⟨d',pd⟩ := RealGrid.left qz
  let t := (((a'+b')+c')+d')+n
  have aa : a'≤t := Nat.le_trans (Nat.le_add_right a' b') (Nat.le_trans (Nat.le_add_right _ c')
    (Nat.le_trans (Nat.le_add_right _ d') (Nat.le_add_right _ n)))
  have bb : b'≤t := Nat.le_trans (Nat.le_add_left b' a') (Nat.le_trans (Nat.le_add_right _ c')
    (Nat.le_trans (Nat.le_add_right _ d') (Nat.le_add_right _ n)))
  have cc : c'≤t := Nat.le_trans (Nat.le_add_left c' _) (Nat.le_trans (Nat.le_add_right _ d')
    (Nat.le_add_right _ n))
  have dd : d'≤t := Nat.le_trans (Nat.le_add_left d' _) (Nat.le_add_right _ n)
  have nn : n≤t := Nat.le_add_left _ _
  obtain ⟨sx,sy⟩ := NamedWindowTransfer.restricted_supply d l
  obtain ⟨_,sz⟩ := NamedWindowTransfer.restricted_supply d r
  obtain ⟨x,hx⟩ := sx t
  obtain ⟨y,hy⟩ := sy t
  obtain ⟨z,hz⟩ := sz t
  have ax : le a x := by obtain ⟨_,_,_,p⟩ := hx;exact p.1
  have zb : le z b := by obtain ⟨_,_,_,p⟩ := hz;exact p.2
  have xy := TubePatch.smaller (pa _ (lower_cutoff aa (projected hx)))
    (weak (pb _ (lower_cutoff bb (projected hy))))
  have yz := TubePatch.smaller (pc _ (lower_cutoff cc (projected hy)))
    (weak (pd _ (lower_cutoff dd (projected hz))))
  exact ⟨x,y,z,lower_cutoff nn hx,lower_cutoff nn hy,lower_cutoff nn hz,ax,xy,yz,zb⟩

private theorem anchor {A B : Family} (sa : Supply A) (sb : Supply B) (e : Agree A B)
    (n : Nat) (j : Int) (hj : 0<j) : ∃ w, Late B n w ∧ Anchor j B w := by
  have c := (NamedGraph.trans sa ⟨e.2,e.1⟩ e).1
  obtain ⟨m,ctrl⟩ := c j hj
  obtain ⟨w,h⟩ := sb (n+m)
  have wm := lower_cutoff (Nat.le_add_left m n) h
  exact ⟨w,lower_cutoff (Nat.le_add_right n m) h,m,fun z lz=>⟨ctrl z w lz wm,ctrl w z wm lz⟩⟩

private theorem one {G : Graph} {V : Value → Value → Family} (g : Integrates G a b)
    (e : Exact G a b V) (rs : Supplied a b V) {x y : Value}
    (ax : le a x) (xy : lt x y) (yb : le y b) (n m : Nat) :
    ∃ w, Late (V x y) m w ∧ Anchor (stage n) (V x y) w := by
  have d := (OrdinaryTag.supply.mp g.1).2
  have s := OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior d ax xy yb (fun _ _ _ _ h=>h)⟩
  exact anchor s (rs x y ax xy yb) (e x y ax xy yb) m (stage n) (positive n)

/-- The joint receipt keeps literally the same rational seam probe for
    its two subspans. The three inner names can use different late stages. -/
theorem witness (g : Integrates G a b) (h : Integrates H a b) (k : Integrates K a b)
    (el : Exact G a b L) (er : Exact H a b R) (ew : Exact K a b W)
    (sl : Supplied a b L) (sr : Supplied a b R) (sw : Supplied a b W)
    (l : Span a b X Y) (r : Span a b Y Z) (co : Adds a b L R W)
    (n : Nat) (j : Int) (hj : 0<j) :
    ∃ x y z u v w, Late (restrict a b X) n x ∧ Late (restrict a b Y) n y ∧
      Late (restrict a b Z) n z ∧ lt x y ∧ lt y z ∧
      Anchor (stage n) (L x y) u ∧ Anchor (stage n) (R y z) v ∧
      Anchor (stage n) (W x z) w ∧ Near j (add u v) w := by
  obtain ⟨x,y,z,lx,ly,lz,ax,xy,yz,zb⟩ := triple (OrdinaryTag.supply.mp g.1).2 l r n
  have ay := Spike.Stack.transV ax (weak xy)
  have yb := Spike.Stack.transV (weak yz) zb
  have xz := TubePatch.smaller xy (weak yz)
  obtain ⟨m,ctrl⟩ := NamedContinuity.close_of_agree (co x y z ax xy yz zb) hj
  obtain ⟨u,lu,au⟩ := one g el sl ax xy yb n m
  obtain ⟨v,lv,av⟩ := one h er sr ay yz zb n m
  obtain ⟨w,lw,aw⟩ := one k ew sw ax xz zb n m
  exact ⟨x,y,z,u,v,w,lx,ly,lz,xy,yz,au,av,aw,ctrl _ _ (assemble lu lv) lw⟩

theorem agrees (g : Integrates G a b) (h : Integrates H a b) (k : Integrates K a b)
    (el : Exact G a b L) (er : Exact H a b R) (ew : Exact K a b W)
    (sl : Supplied a b L) (sr : Supplied a b R) (sw : Supplied a b W)
    (l : Span a b X Y) (r : Span a b Y Z) (co : Adds a b L R W) :
    Agree (pair (completed a b X Y L) (completed a b Y Z R)) (completed a b X Z W) := by
  have whole : Span a b X Z := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  have s₁ := PiecewiseMesh.supply.mpr ⟨NamedCompletedSeams.supply g el sl l,
    NamedCompletedSeams.supply h er sr r⟩
  have s₂ := NamedCompletedSeams.supply k ew sw whole
  have c₁ := PiecewiseMesh.close (NamedCompletedSeams.cauchy g el sl l)
    (NamedCompletedSeams.cauchy h er sr r)
  have c₂ := NamedCompletedSeams.cauchy k ew sw whole
  apply (RelationalTail.same_iff s₁ s₂ c₁ c₂).mpr
  apply (JoinAudit.close_iff s₁ s₂ c₁ c₂).mp
  intro n j hj
  obtain ⟨x,y,z,u,v,w,lx,ly,lz,xy,yz,au,av,aw,p,q⟩ := witness g h k el er ew sl sr sw l r co n j hj
  have lu : Late (completed a b X Y L) n u := ⟨n,Nat.le_refl _,x,y,lx,ly,xy,au⟩
  have lv : Late (completed a b Y Z R) n v := ⟨n,Nat.le_refl _,y,z,ly,lz,yz,av⟩
  have lw : Late (completed a b X Z W) n w :=
    ⟨n,Nat.le_refl _,x,z,lx,lz,TubePatch.smaller xy (weak yz),aw⟩
  exact ⟨_,_,assemble lu lv,lw,p,q⟩

theorem plus (g : Integrates G a b) (h : Integrates H a b) (k : Integrates K a b)
    (el : Exact G a b L) (er : Exact H a b R) (ew : Exact K a b W)
    (sl : Supplied a b L) (sr : Supplied a b R) (sw : Supplied a b W)
    (l : Span a b X Y) (r : Span a b Y Z) (co : Adds a b L R W) :
    MovingSeam.PlusCuts (completed a b X Y L) (completed a b Y Z R) (completed a b X Z W) := by
  have whole : Span a b X Z := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  have s₁ := PiecewiseMesh.supply.mpr ⟨NamedCompletedSeams.supply g el sl l,
    NamedCompletedSeams.supply h er sr r⟩
  have s₂ := NamedCompletedSeams.supply k ew sw whole
  have c₁ := PiecewiseMesh.close (NamedCompletedSeams.cauchy g el sl l)
    (NamedCompletedSeams.cauchy h er sr r)
  intro p
  obtain ⟨d,u⟩ := FixedSorted.both s₁ s₂ (agrees g h k el er ew sl sr sw l r co) p
  obtain ⟨v,w⟩ := PiecewiseMesh.addition s₁ c₁ p
  exact ⟨d.symm.trans v,u.symm.trans w⟩

theorem actual (g : Integrates G a b) (h : Integrates H a b) (k : Integrates K a b)
    (el : Exact G a b L) (er : Exact H a b R) (ew : Exact K a b W)
    (sl : Supplied a b L) (sr : Supplied a b R) (sw : Supplied a b W)
    (l : Span a b X Y) (r : Span a b Y Z) (co : Adds a b L R W) :
    MovingSeam.PlusCuts (RealWindow.readings G a b X Y) (RealWindow.readings H a b Y Z)
      (RealWindow.readings K a b X Z) := by
  have whole : Span a b X Z := ⟨l.1,CutHost.trans l.2.1 r.2.1,r.2.2⟩
  have tL := FixedSorted.both (RealWindow.restriction g.1 g.2 l).1
    (NamedCompletedSeams.supply g el sl l) (NamedCompletedSeams.agreement g el sl l)
  have tR := FixedSorted.both (RealWindow.restriction h.1 h.2 r).1
    (NamedCompletedSeams.supply h er sr r) (NamedCompletedSeams.agreement h er sr r)
  have tW := FixedSorted.both (RealWindow.restriction k.1 k.2 whole).1
    (NamedCompletedSeams.supply k ew sw whole) (NamedCompletedSeams.agreement k ew sw whole)
  intro p
  obtain ⟨pLo,pUp⟩ := plus g h k el er ew sl sr sw l r co p
  constructor
  · refine (tW p).1.trans (pLo.trans ⟨?_,?_⟩)
    · rintro ⟨q,z,u,v,e⟩
      exact ⟨q,z,(tL q).1.mpr u,(tR z).1.mpr v,e⟩
    · rintro ⟨q,z,u,v,e⟩
      exact ⟨q,z,(tL q).1.mp u,(tR z).1.mp v,e⟩
  · refine (tW p).2.trans (pUp.trans ⟨?_,?_⟩)
    · rintro ⟨q,z,u,v,e⟩
      exact ⟨q,z,(tL q).2.mpr u,(tR z).2.mpr v,e⟩
    · rintro ⟨q,z,u,v,e⟩
      exact ⟨q,z,(tL q).2.mp u,(tR z).2.mp v,e⟩

#print axioms plus
#print axioms actual
#print axioms triple
#print axioms witness
#print axioms agrees
end AnchoredSeamComposition
