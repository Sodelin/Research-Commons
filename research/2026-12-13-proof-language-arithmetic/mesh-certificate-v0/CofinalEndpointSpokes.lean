import TwoEndpointAgreement
set_option autoImplicit false
namespace CofinalEndpointSpokes
open ModulusZone (Value)
open RationalDensity (Graph)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open RelationalTail (Supply Late lower_cutoff)
open OrdinaryTag (ordinary)
open OrdinaryFreeSeam (Integrates)
open OrientedCut (neg)
open NamedGraph (Agree)
open CutHost (Point rat)
open NamedCompletedSeams (Anchor completed)
open NamedWindowTransfer (restrict)
open MixedMesh (stage)
variable {a b c : Value} {G H : Graph}

def Right (G H : Graph) (c b : Value) :=
  ∀ x, lt c x → lt x b → ∃ t, lt x t ∧ lt t b ∧ Agree (ordinary G c t) (ordinary H c t)

def Left (G H : Graph) (a c : Value) :=
  ∀ x, lt a x → lt x c → ∃ t, lt a t ∧ lt t x ∧ Agree (ordinary G t c) (ordinary H t c)

theorem flip_agree {x y : Value} :
    Agree (ordinary G x y) (ordinary H x y) ↔
      Agree (ordinary (TwoEndpointRepair.flip G) (neg y) (neg x))
        (ordinary (TwoEndpointRepair.flip H) (neg y) (neg x)) := by
  constructor <;> intro h <;> constructor <;> intro j hj
  · obtain ⟨n,p⟩ := h.1 j hj
    exact ⟨n,fun _ _ u v=>p _ _ (TwoEndpointRepair.late_flip.mpr u) (TwoEndpointRepair.late_flip.mpr v)⟩
  · obtain ⟨n,p⟩ := h.2 j hj
    exact ⟨n,fun _ _ u v=>p _ _ (TwoEndpointRepair.late_flip.mpr u) (TwoEndpointRepair.late_flip.mpr v)⟩
  · obtain ⟨n,p⟩ := h.1 j hj
    exact ⟨n,fun _ _ u v=>p _ _ (TwoEndpointRepair.late_flip.mp u) (TwoEndpointRepair.late_flip.mp v)⟩
  · obtain ⟨n,p⟩ := h.2 j hj
    exact ⟨n,fun _ _ u v=>p _ _ (TwoEndpointRepair.late_flip.mp u) (TwoEndpointRepair.late_flip.mp v)⟩

theorem flip_spokes (h : Left G H a c) :
    Right (TwoEndpointRepair.flip G) (TwoEndpointRepair.flip H) (neg c) (neg a) := by
  intro x cx xa
  have l : lt a (neg x) := TwoEndpointRepair.strict_flip.mp
    (show lt (neg (neg x)) (neg a) from (OrientedCut.involution x).symm ▸ xa)
  have r : lt (neg x) c := TwoEndpointRepair.strict_flip.mp
    (show lt (neg c) (neg (neg x)) from (OrientedCut.involution x).symm ▸ cx)
  obtain ⟨t,at',tx,e⟩ := h (neg x) l r
  have r' := TwoEndpointRepair.strict_flip.mpr tx
  rw [OrientedCut.involution] at r'
  exact ⟨neg t,r',TwoEndpointRepair.strict_flip.mpr at',flip_agree.mp e⟩

theorem prefix_supply (s : Supply (ordinary H a b)) {x y : Value}
    (ax : le a x) (xy : lt x y) (yb : le y b) : Supply (ordinary H x y) :=
  OrdinaryTag.supply.mpr ⟨xy,FreeReflection.interior (OrdinaryTag.supply.mp s).2 ax xy yb
    (fun _ _ _ _ h=>h)⟩

theorem repair_right (g : Integrates G a b) (s : Supply (ordinary H a b))
    (e : Right G H a b) (r : LocalBoundTailRepair.BoundedNear H a b) : Integrates H a b := by
  have cf : DensePrefixTailRepair.Cofinal H a b := by
    intro x ax xb
    obtain ⟨t,xt,tb,p⟩ := e x ax xb
    have at' := TubePatch.smaller ax (weak xt)
    have ig := (IntrinsicNamedAddition.restrict g (refl _) at' (weak tb)).1
    have ih := prefix_supply s (refl _) at' (weak tb)
    exact ⟨t,xt,weak tb,ih,CleanCut.cut ih (NamedGraph.trans ig.1 ⟨p.2,p.1⟩ p).1⟩
  exact ⟨s,CleanCut.cut s (DensePrefixTailRepair.cauchy cf
    (DensePrefixTailRepair.from_box (LocalBoundTailRepair.box (OrdinaryTag.supply.mp g.1).1 r)))⟩

private theorem common_anchor {L R : RelationalTail.Family} (s : Supply L)
    (cl : RelationalTail.Cauchy L) (e : Agree L R) (j : Int) (hj : 0<j) :
    ∃ w, Anchor j L w ∧ Anchor j R w := by
  obtain ⟨n,f⟩ := cl j hj
  obtain ⟨m,g⟩ := NamedContinuity.close_of_agree e hj
  obtain ⟨w,h⟩ := s (n+m)
  have l := lower_cutoff (Nat.le_add_right n m) h
  have r := lower_cutoff (Nat.le_add_left m n) h
  exact ⟨w,⟨n,fun z p=>⟨f z w p l,f w z l p⟩⟩,⟨m,fun z p=>g w z r p⟩⟩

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
  have inner : Agree (completed a b (rat a) (rat b) (ordinary G))
      (completed a b (rat a) (rat b) (ordinary H)) := by
    apply (RelationalTail.same_iff sg' sh' cg ch).mpr
    apply JoinAudit.exact_enough sg' sh' cg ch
    intro n
    obtain ⟨l,u,lb,bu,fine,_,_⟩ := ClosureTag.estimate_rat b (positive n)
    obtain ⟨q,aq,lq,qb⟩ : ∃ q, lt a q ∧ lt l q ∧ lt q b := by
      by_cases v : a.v*l.d<l.v*a.d
      · obtain ⟨q,p,qb⟩ := CutHost.dense (CutHost.embed.mpr lb)
        have lq := CutHost.embed.mp p
        exact ⟨q,TubePatch.smaller v (weak lq),lq,CutHost.embed.mp qb⟩
      · obtain ⟨q,p,qb⟩ := CutHost.dense (CutHost.embed.mpr ab)
        have aq := CutHost.embed.mp p
        exact ⟨q,aq,TubePatch.larger (order v) aq,CutHost.embed.mp qb⟩
    obtain ⟨t,qt,tb,p⟩ := co q aq qb
    have at' := TubePatch.smaller aq (weak qt)
    have l_t := TubePatch.smaller lq (weak qt)
    have t_u := TubePatch.smaller tb (weak bu)
    have ig := (IntrinsicNamedAddition.restrict g (refl _) at' (weak tb)).1
    obtain ⟨w,ag,ah⟩ := common_anchor ig.1 (MixedCriterion.law ig.2) p (stage n) (positive n)
    have lt' : Late (restrict a b (rat b)) n t :=
      ⟨n,Nat.le_refl _,⟨l,u,lb,bu,fine,weak l_t,weak t_u⟩,weak at',weak tb⟩
    have la : Late (restrict a b (rat a)) n a :=
      NamedWindowTransfer.from_late (RealGrid.fixed a n) ⟨refl _,weak ab⟩
    exact ⟨w,w,⟨n,Nat.le_refl _,a,t,la,lt',at',ag⟩,⟨n,Nat.le_refl _,a,t,la,lt',at',ah⟩,rfl⟩
  have u := NamedCompletedSeams.agreement g eg sg s
  have v := NamedCompletedSeams.agreement h eh sh s
  have w := NamedGraph.trans sh' (NamedGraph.trans sg' u inner) ⟨v.2,v.1⟩
  have gl := (IntrinsicNamedAddition.restrict g (refl _) ab (refl _)).2
  have hl := (IntrinsicNamedAddition.restrict h (refl _) ab (refl _)).2
  exact NamedGraph.trans (RealWindow.restriction h.1 h.2 s).1
    (NamedGraph.trans (RealWindow.restriction g.1 g.2 s).1 gl w) ⟨hl.2,hl.1⟩

theorem halves (g : Integrates G a b) (s : Supply (ordinary H a b))
    (ac : lt a c) (cb : lt c b) (l : Left G H a c) (r : Right G H c b)
    (lb : TwoEndpointRepair.LeftBound H a b) (rb : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H a c ∧ Integrates H c b ∧
      Agree (ordinary G a c) (ordinary H a c) ∧ Agree (ordinary G c b) (ordinary H c b) := by
  have igl := (IntrinsicNamedAddition.restrict g (refl _) ac (weak cb)).1
  have igr := (IntrinsicNamedAddition.restrict g (weak ac) cb (refl _)).1
  have sl := prefix_supply s (refl _) ac (weak cb)
  have sr := prefix_supply s (weak ac) cb (refl _)
  have b_left : TwoEndpointRepair.LeftBound H a c := by
    obtain ⟨l,u,m,hm,f⟩ := lb
    exact ⟨l,u,m,hm,fun t v at' tc tag e=>f t v at' (Spike.Stack.transV tc (weak cb)) tag e⟩
  have b_right : LocalBoundTailRepair.BoundedNear H c b := by
    obtain ⟨l,u,m,hm,f⟩ := rb
    exact ⟨l,u,m,hm,fun t v ct tb tag e=>f t v (Spike.Stack.transV (weak ac) ct) tb tag e⟩
  have sf : Supply (ordinary (TwoEndpointRepair.flip H) (neg c) (neg a)) :=
    fun n=>let ⟨v,p⟩ := sl n; ⟨v,TwoEndpointRepair.late_flip.mp p⟩
  have lf := flip_spokes l
  have gf := TwoEndpointRepair.flip_integrates igl
  have hf := repair_right gf sf lf (TwoEndpointRepair.left_flip b_left)
  have hl : Integrates H a c :=
    ⟨sl,CleanCut.cut sl (TwoEndpointRepair.flip_cauchy.mpr (MixedCriterion.law hf.2))⟩
  have hr := repair_right igr sr r b_right
  exact ⟨hl,hr,flip_agree.mpr (fixed_total gf hf lf),fixed_total igr hr r⟩

theorem join_same {a b c : Value} (ab : lt a b) (bc : lt b c)
    (l : Integrates H a b) (r : Integrates H b c) : Integrates H a c := by
  have glue := (OrdinaryFreeSeam.criterion ab bc).mpr ⟨l,r⟩
  have to (t v : Value) (e : H t v) : FreeSeam.glue b H H t v := by
    by_cases z : t.v*b.d<b.v*t.d
    · exact .inl ⟨weak z,e⟩
    · exact .inr ⟨order z,e⟩
  have back (t v : Value) (e : FreeSeam.glue b H H t v) : H t v := e.elim And.right And.right
  have s : Supply (ordinary H a c) := by
    intro n
    obtain ⟨v,i,ni,x⟩ := glue.1 n
    exact ⟨v,i,ni,OrdinaryDirectedUnion.lift back x⟩
  have q := MixedCriterion.law glue.2
  exact ⟨s,CleanCut.cut s (fun j hj=>let ⟨n,p⟩ := q j hj; ⟨n,by
    rintro v w ⟨i,ni,e⟩ ⟨k,nk,f⟩
    exact p v w ⟨i,ni,OrdinaryDirectedUnion.lift to e⟩ ⟨k,nk,OrdinaryDirectedUnion.lift to f⟩⟩)⟩

theorem total (g : Integrates G a b) (s : Supply (ordinary H a b))
    (ac : lt a c) (cb : lt c b) (l : Left G H a c) (r : Right G H c b)
    (lb : TwoEndpointRepair.LeftBound H a b) (rb : LocalBoundTailRepair.BoundedNear H a b) :
    Integrates H a b ∧ Agree (ordinary G a b) (ordinary H a b) := by
  obtain ⟨hl,hr,el,er⟩ := halves g s ac cb l r lb rb
  have h := join_same ac cb hl hr
  have ab := TubePatch.smaller ac (weak cb)
  have left := IntrinsicNamedAddition.rational_span (refl _) ac (weak cb)
  have right := IntrinsicNamedAddition.rational_span (weak ac) cb (refl _)
  have whole := IntrinsicNamedAddition.rational_span (refl _) ab (refl _)
  have gp := RealJoin.ordinary g.1 g.2 left right
  have hp := RealJoin.ordinary h.1 h.2 left right
  have link {x y : Value} (ax : le a x) (xy : lt x y) (yb : le y b)
      (e : Agree (ordinary G x y) (ordinary H x y)) :
      Agree (RealWindow.readings G a b (rat x) (rat y)) (RealWindow.readings H a b (rat x) (rat y)) := by
    obtain ⟨gl,ge⟩ := IntrinsicNamedAddition.restrict g ax xy yb
    obtain ⟨rl,re⟩ := IntrinsicNamedAddition.restrict h ax xy yb
    exact NamedGraph.trans rl.1 (NamedGraph.trans gl.1 ⟨ge.2,ge.1⟩ e) re
  have L := FixedSorted.both (RealWindow.restriction g.1 g.2 left).1
    (RealWindow.restriction h.1 h.2 left).1 (link (refl _) ac (weak cb) el)
  have R := FixedSorted.both (RealWindow.restriction g.1 g.2 right).1
    (RealWindow.restriction h.1 h.2 right).1 (link (weak ac) cb (refl _) er)
  have gs := RealWindow.restriction g.1 g.2 whole
  have hs := RealWindow.restriction h.1 h.2 whole
  have eW := (RelationalTail.same_iff gs.1 hs.1 (MixedCriterion.law gs.2) (MixedCriterion.law hs.2)).mpr (by
    intro v
    refine (gp v).1.trans ((Iff.intro ?_ ?_).trans (hp v).1.symm)
    · rintro ⟨x,y,p,q,e⟩
      exact ⟨x,y,(L x).1.mp p,(R y).1.mp q,e⟩
    · rintro ⟨x,y,p,q,e⟩
      exact ⟨x,y,(L x).1.mpr p,(R y).1.mpr q,e⟩)
  have q := (IntrinsicNamedAddition.restrict h (refl _) ab (refl _)).2
  exact ⟨h,NamedGraph.trans hs.1 (NamedGraph.trans gs.1
    (IntrinsicNamedAddition.restrict g (refl _) ab (refl _)).2 eW) ⟨q.2,q.1⟩⟩

#print axioms join_same
#print axioms total
#print axioms flip_agree
#print axioms flip_spokes
#print axioms repair_right
#print axioms fixed_total
#print axioms halves
end CofinalEndpointSpokes
