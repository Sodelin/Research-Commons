import CofinalEndpointSpokes
set_option autoImplicit false
namespace ApproximateSpokes
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Supply Late lower_cutoff Sep Cauchy)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open OrientedCut (neg)
open NamedGraph (Agree)
open CutHost (Point rat)
open NamedCompletedSeams (Anchor completed)
open NamedWindowTransfer (restrict)
open MovingWindow (Near)
open EndpointMotion (add)
open MixedMesh (stage base)
open FreeSeam (Block)
variable {a b c : Value} {G H : Graph}

def Right (G H : Graph) (a b : Value) :=
  ∀ x, lt a x → lt x b → ∀ n : Nat, ∀ j : Int, 0<j →
    ∃ t, lt x t ∧ lt t b ∧ ∃ v w,
      Late (ordinary G a t) n v ∧ Late (ordinary H a t) n w ∧ Near j v w

def Diagonal (G H : Graph) (a b : Value) :=
  ∀ x, lt a x → lt x b → ∀ n : Nat,
    ∃ t, lt x t ∧ lt t b ∧ ∃ v w,
      Late (ordinary G a t) n v ∧ Late (ordinary H a t) n w ∧ Near (stage n) v w

private theorem stageLe {i r : Nat} (h : i≤r) : stage i≤stage r := by
  have q : Int.ofNat i ≤ Int.ofNat r := by
    induction h with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin q (refl _)

theorem diagonal_iff : Diagonal G H a b ↔ Right G H a b := by
  constructor
  · intro d x ax xb n j hj
    obtain ⟨m,e⟩ := oneRep hj
    change j=stage m at e
    obtain ⟨t,xt,tb,v,w,p,q,h⟩ := d x ax xb (n+m)
    exact ⟨t,xt,tb,v,w,lower_cutoff (Nat.le_add_right n m) p,lower_cutoff (Nat.le_add_right n m) q,
      FiniteModulusSum.monotone hj (e ▸ stageLe (Nat.le_add_left m n)) h⟩
  · intro d x ax xb n
    exact d x ax xb n _ (positive n)

theorem uniform_prefix (g : Integrates G a b) (j : Int) (hj : 0<j) :
    ∃ n, ∀ t, lt a t → le t b → ∀ v w,
      Late (ordinary G a t) n v → Late (ordinary G a t) n w → Near j v w := by
  have d := (OrdinaryTag.supply.mp g.1).2
  obtain ⟨n,c⟩ := OrdinarySqueeze.near_cauchy g.1 (MixedCriterion.law g.2) j hj
  refine ⟨n,?_⟩
  intro t at' tb v w vp wp
  obtain ⟨pad⟩ := StepMesh.supply tb (stage n)
  obtain ⟨z,zp⟩ := MixedMesh.readable d (positive n) (weak at') (refl _) pad
  have lift {v : Value} (p : Late (ordinary G a t) n v) : Late (base G a b) n (add v z) := by
    obtain ⟨i,ni,r⟩ := p
    exact ⟨n,Nat.le_refl _,FreeSeam.join (FreeReflection.weaken (positive n) (stageLe ni)
      (OrdinaryTag.embed (positive i) r (refl _) tb)) ⟨pad,zp⟩⟩
  exact ⟨fun h=>c _ _ (lift wp) (lift vp) ((FamilyFTC.shiftSep _ _ _ _).mpr h),
    fun h=>c _ _ (lift vp) (lift wp) ((FamilyFTC.shiftSep _ _ _ _).mpr h)⟩

theorem tail_witness (g : Integrates G a b) (h : Integrates H a b)
    (co : Right G H a b) :
    JoinAudit.OftenClose (completed a b (rat a) (rat b) (ordinary G))
      (completed a b (rat a) (rat b) (ordinary H)) := by
  intro n j hj
  obtain ⟨i,p⟩ := uniform_prefix g (stage n) (positive n)
  obtain ⟨k,q⟩ := uniform_prefix h (stage n) (positive n)
  have ab := (OrdinaryTag.supply.mp g.1).1
  obtain ⟨l,u,lb,bu,fine,_,_⟩ := ClosureTag.estimate_rat b (positive n)
  obtain ⟨x,ax,lx,xb⟩ : ∃ x, lt a x ∧ lt l x ∧ lt x b := by
    by_cases t : a.v*l.d<l.v*a.d
    · obtain ⟨x,pa,pb⟩ := CutHost.dense (CutHost.embed.mpr lb)
      have lx := CutHost.embed.mp pa
      exact ⟨x,TubePatch.smaller t (weak lx),lx,CutHost.embed.mp pb⟩
    · obtain ⟨x,pa,pb⟩ := CutHost.dense (CutHost.embed.mpr ab)
      have ax := CutHost.embed.mp pa
      exact ⟨x,ax,TubePatch.larger (order t) ax,CutHost.embed.mp pb⟩
  obtain ⟨t,xt,tb,v,w,pv,pw,h⟩ := co x ax xb (i+k) j hj
  have at' := TubePatch.smaller ax (weak xt)
  have l_t := TubePatch.smaller lx (weak xt)
  have t_u := TubePatch.smaller tb (weak bu)
  have lt' : Late (restrict a b (rat b)) n t :=
    ⟨n,Nat.le_refl _,⟨l,u,lb,bu,fine,weak l_t,weak t_u⟩,weak at',weak tb⟩
  have la : Late (restrict a b (rat a)) n a :=
    NamedWindowTransfer.from_late (RealGrid.fixed a n) ⟨refl _,weak ab⟩
  have av : Anchor (stage n) (ordinary G a t) v :=
    ⟨i,fun z hz=>p t at' (weak tb) v z (lower_cutoff (Nat.le_add_right i k) pv) hz⟩
  have aw : Anchor (stage n) (ordinary H a t) w :=
    ⟨k,fun z hz=>q t at' (weak tb) w z (lower_cutoff (Nat.le_add_left k i) pw) hz⟩
  exact ⟨v,w,⟨n,Nat.le_refl _,a,t,la,lt',at',av⟩,⟨n,Nat.le_refl _,a,t,la,lt',at',aw⟩,h.1,h.2⟩

theorem fixed_total (g : Integrates G a b) (h : Integrates H a b) (co : Right G H a b) :
    Agree (ordinary G a b) (ordinary H a b) := by
  have ab := (OrdinaryTag.supply.mp g.1).1
  have s := IntrinsicNamedAddition.rational_span (refl _) ab (refl _)
  have eg := IntrinsicNamedAddition.self_exact g
  have eh := IntrinsicNamedAddition.self_exact h
  have sg := IntrinsicNamedAddition.self_supplied g
  have sh := IntrinsicNamedAddition.self_supplied h
  have sg' := NamedCompletedSeams.supply g eg sg s
  have sh' := NamedCompletedSeams.supply h eh sh s
  have cg := NamedCompletedSeams.cauchy g eg sg s
  have ch := NamedCompletedSeams.cauchy h eh sh s
  have inner := (RelationalTail.same_iff sg' sh' cg ch).mpr
    ((JoinAudit.close_iff sg' sh' cg ch).mp (tail_witness g h co))
  have u := NamedCompletedSeams.agreement g eg sg s
  have v := NamedCompletedSeams.agreement h eh sh s
  have w := NamedGraph.trans sh' (NamedGraph.trans sg' u inner) ⟨v.2,v.1⟩
  have gl := (IntrinsicNamedAddition.restrict g (refl _) ab (refl _)).2
  have hl := (IntrinsicNamedAddition.restrict h (refl _) ab (refl _)).2
  exact NamedGraph.trans (RealWindow.restriction h.1 h.2 s).1
    (NamedGraph.trans (RealWindow.restriction g.1 g.2 s).1 gl w) ⟨hl.2,hl.1⟩

def Left (G H : Graph) (a b : Value) :=
  ∀ x, lt a x → lt x b → ∀ n : Nat, ∀ j : Int, 0<j →
    ∃ t, lt a t ∧ lt t x ∧ ∃ v w,
      Late (ordinary G t b) n v ∧ Late (ordinary H t b) n w ∧ Near j v w

theorem flip_left (h : Left G H a b) :
    Right (TwoEndpointRepair.flip G) (TwoEndpointRepair.flip H) (neg b) (neg a) := by
  intro x bx xa n j hj
  have l : lt a (neg x) := TwoEndpointRepair.strict_flip.mp
    (show lt (neg (neg x)) (neg a) from (OrientedCut.involution x).symm ▸ xa)
  have r : lt (neg x) b := TwoEndpointRepair.strict_flip.mp
    (show lt (neg b) (neg (neg x)) from (OrientedCut.involution x).symm ▸ bx)
  obtain ⟨t,at',tx,v,w,p,q,e⟩ := h (neg x) l r n j hj
  have r' := TwoEndpointRepair.strict_flip.mpr tx
  rw [OrientedCut.involution] at r'
  exact ⟨neg t,r',TwoEndpointRepair.strict_flip.mpr at',v,w,
    TwoEndpointRepair.late_flip.mp p,TwoEndpointRepair.late_flip.mp q,e⟩

theorem halves (g : Integrates G a b) (h : Integrates H a b)
    (ac : lt a c) (cb : lt c b) (l : Left G H a c) (r : Right G H c b) :
      Agree (ordinary G a c) (ordinary H a c) ∧ Agree (ordinary G c b) (ordinary H c b) := by
  have gl := (IntrinsicNamedAddition.restrict g (refl _) ac (weak cb)).1
  have hl := (IntrinsicNamedAddition.restrict h (refl _) ac (weak cb)).1
  have gr := (IntrinsicNamedAddition.restrict g (weak ac) cb (refl _)).1
  have hr := (IntrinsicNamedAddition.restrict h (weak ac) cb (refl _)).1
  exact ⟨CofinalEndpointSpokes.flip_agree.mpr
    (fixed_total (TwoEndpointRepair.flip_integrates gl)
      (TwoEndpointRepair.flip_integrates hl) (flip_left l)),fixed_total gr hr r⟩

/-- A total equality also produces actual increasingly accurate spoke receipts.
    The witness endpoint is chosen after both real-grid convergence cutoffs. -/
theorem converse (g : Integrates G a b) (h : Integrates H a b)
    (e : Agree (ordinary G a b) (ordinary H a b)) : Right G H a b := by
  intro x ax xb n j hj
  have h2 := mulPos (positive 1) hj
  have h4 := mulPos (positive 1) h2
  have ab := (OrdinaryTag.supply.mp g.1).1
  have s := IntrinsicNamedAddition.rational_span (refl _) ab (refl _)
  have gl := (IntrinsicNamedAddition.restrict g (refl _) ab (refl _)).2
  have hl := (IntrinsicNamedAddition.restrict h (refl _) ab (refl _)).2
  have common := NamedGraph.trans h.1 (NamedGraph.trans g.1 ⟨gl.2,gl.1⟩ e) hl
  obtain ⟨d,cc⟩ := NamedContinuity.close_of_agree common h4
  have eg := IntrinsicNamedAddition.self_exact g
  have eh := IntrinsicNamedAddition.self_exact h
  have sg := IntrinsicNamedAddition.self_supplied g
  have sh := IntrinsicNamedAddition.self_supplied h
  obtain ⟨v,lv,p,_,vp⟩ := NamedCompletedSeams.common g eg sg s d _ h2
  obtain ⟨w,lw,q,_,wq⟩ := NamedCompletedSeams.common h eh sh s d _ h4
  let N := p+q
  obtain ⟨l,u,lb,bu,fine,_,_⟩ := ClosureTag.estimate_rat b (positive N)
  obtain ⟨t,xt,lt',tb⟩ : ∃ t, lt x t ∧ lt l t ∧ lt t b := by
    by_cases e : x.v*l.d<l.v*x.d
    · obtain ⟨t,p,r⟩ := CutHost.dense (CutHost.embed.mpr lb)
      have lt' := CutHost.embed.mp p
      exact ⟨t,TubePatch.smaller e (weak lt'),lt',CutHost.embed.mp r⟩
    · obtain ⟨t,p,r⟩ := CutHost.dense (CutHost.embed.mpr xb)
      have xt := CutHost.embed.mp p
      exact ⟨t,xt,TubePatch.larger (order e) xt,CutHost.embed.mp r⟩
  have at' := TubePatch.smaller ax (weak xt)
  have la : Late (restrict a b (rat a)) N a :=
    NamedWindowTransfer.from_late (RealGrid.fixed a N) ⟨refl _,weak ab⟩
  have lt'' : Late (restrict a b (rat b)) N t :=
    ⟨N,Nat.le_refl _,⟨l,u,lb,bu,fine,weak lt',weak (TubePatch.smaller tb (weak bu))⟩,weak at',weak tb⟩
  obtain ⟨i,gi⟩ := uniform_prefix g (stage N) (positive N)
  obtain ⟨k,hk⟩ := uniform_prefix h (stage N) (positive N)
  obtain ⟨vg,vg'⟩ := sg a t (refl _) at' (weak tb) (n+i)
  obtain ⟨vh,vh'⟩ := sh a t (refl _) at' (weak tb) (n+k)
  have ag : Anchor (stage N) (ordinary G a t) vg :=
    ⟨i,fun z l=>gi t at' (weak tb) vg z (lower_cutoff (Nat.le_add_left i n) vg') l⟩
  have ah : Anchor (stage N) (ordinary H a t) vh :=
    ⟨k,fun z l=>hk t at' (weak tb) vh z (lower_cutoff (Nat.le_add_left k n) vh') l⟩
  have wg : Late (completed a b (rat a) (rat b) (ordinary G)) N vg :=
    ⟨N,Nat.le_refl _,a,t,la,lt'',at',ag⟩
  have wh : Late (completed a b (rat a) (rat b) (ordinary H)) N vh :=
    ⟨N,Nat.le_refl _,a,t,la,lt'',at',ah⟩
  have vg_v := vp _ (lower_cutoff (Nat.le_add_right p q) wg)
  have w_vh := wq _ (lower_cutoff (Nat.le_add_left q p) wh)
  exact ⟨t,xt,tb,vg,vh,lower_cutoff (Nat.le_add_right n i) vg',
    lower_cutoff (Nat.le_add_right n k) vh',TubeAtlas.near_join ⟨vg_v.2,vg_v.1⟩
      (TubeAtlas.near_join (cc v w lv lw) w_vh)⟩

theorem iff_total (g : Integrates G a b) (h : Integrates H a b) :
    Diagonal G H a b ↔ Agree (ordinary G a b) (ordinary H a b) :=
  diagonal_iff.trans ⟨fixed_total g h,converse g h⟩

#print axioms converse
#print axioms iff_total
#print axioms diagonal_iff
#print axioms uniform_prefix
#print axioms tail_witness
#print axioms fixed_total
#print axioms flip_left
#print axioms halves
end ApproximateSpokes
