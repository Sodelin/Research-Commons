import IntrinsicCharts
set_option autoImplicit false
namespace IntrinsicCharts
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Sep Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open CutHost (rat name name_exact)
open IntrinsicGauge (Assignment)
open GaugeComparison (Ordered)
open GaugeBar (Bar)
open IntrinsicReal (Frame acc)
open IntrinsicSlope (Continuous)
open RateGate (Ready)
open SignedQuotient (Apart rate)
open NamedContinuity (Center)
open MetricChart (Close)
variable {a b x y z l u p q r s : Value} {j k : Int} {D : Assignment}
variable {L U : Value → Prop} {X Y : Family}
private theorem tl (p : le x y) (q : lt y z) : lt x z := by
  have f := scale z.pos p
  have g := ltScale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact weakStrict f g

private theorem tt (p : lt x y) (q : le y z) : lt x z := by
  have f := ltScale z.pos p
  have g := scale x.pos q
  apply ltUnscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g





private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have w := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w


-- Since the two open patches contain the same completed point, their
-- rational overlap meets the domain even if the point is an endpoint.
theorem common (ab : le a b) (c : Core L U)
    (lo' : ∀ x, lt x a → L x) (hi' : ∀ x, lt b x → U x)
    (lp : L p) (uq : U q) (lr : L r) (us : U s) :
    ∃ x, le a x ∧ le x b ∧ lt p x ∧ lt x q ∧ lt r x ∧ lt x s := by
  obtain ⟨m,ml,pm,rm⟩ : ∃ m, L m ∧ le p m ∧ le r m := by
    by_cases h : p.v*r.d<r.v*p.d
    · exact ⟨_,lr,weak h,refl _⟩
    exact ⟨_,lp,refl _,order h⟩
  obtain ⟨x,mx,lx⟩ := c.left _ ml
  have inside (t : Value) (at' : le a t) (tb : le t b) (mt : lt m t) (lt' : L t) :=
    And.intro at' (And.intro tb (And.intro (tl pm mt) (And.intro (CutAudit.separated c lt' uq)
      (And.intro (tl rm mt) (CutAudit.separated c lt' us)))))
  by_cases h : x.v*a.d<a.v*x.d
  · obtain ⟨v,va,uv⟩ := c.right _ uq
    obtain ⟨w,wa,uw⟩ := c.right _ us
    have av : le a v := order (fun e => c.apart _ (lo' _ e) uv)
    have aw : le a w := order (fun e => c.apart _ (lo' _ e) uw)
    exact ⟨a,refl _,ab,tt (tl pm mx) (weak h),tl av va,tt (tl rm mx) (weak h),tl aw wa⟩
  exact ⟨x,inside x (order h) (order (fun e => c.apart _ lx (hi' _ e))) mx lx⟩

private theorem joint (hl : lt x y) (hu : lt p q) :
    ∃ j : Int, 0<j ∧ Sep j x y ∧ Sep j p q := by
  have i := mulPos x.pos y.pos
  have t := mulPos p.pos q.pos
  have v := orderJoin (refl (x.d*y.d)) (weak t)
  rw [Int.add_zero] at v
  have w := orderJoin (refl (p.d*q.d)) (weak i)
  rw [Int.add_zero,comm (p.d*q.d)] at w
  exact ⟨_,tri i v,tri (gapSep hl) (rightScale ((gap _ _).mp hl) v),
    tri (gapSep hu) (rightScale ((gap _ _).mp hu) w)⟩

theorem transfer (ab : le a b) (o : Ordered D D a b) (h : Charts D a b)
    (c : Core L U) (lo₀ : ∀ t, lt t a → L t) (hi₀ : ∀ t, lt b t → U t)
    (e₀ : ∀ t, (Lower X t ↔ L t) ∧ (Upper X t ↔ U t))
    (dy : D L U Y) (sy : Ready Y) :
    Continuous D a b X Y := by
  intro l u yl yu
  obtain ⟨v,lv,yv⟩ := CleanCut.roundedL sy.1 sy.2 yl
  obtain ⟨w,wu,yw⟩ := CleanCut.roundedU sy.1 sy.2 yu
  obtain ⟨j,hj,e,f⟩ := joint lv wu
  have hj' := mulPos (positive 1) hj
  have k := h _ hj'
  obtain ⟨p,q,m,n,⟨lp,uq,⟨Z,dz,sz,cz,zm,zn⟩,mn,i⟩,_⟩ :=
    k.1 _ _ c lo₀ hi₀
  have yz := o _ _ c lo₀ hi₀
  have vn := CleanCut.separated sz (RelationalTail.lower_transfer sy.1
    (yz Y Z dy dz sy.1 sz sy.2 cz) yv) zn
  have mw := CleanCut.separated sy.1 (RelationalTail.lower_transfer sz
    (yz Z Y dz dy sz sy.1 cz sy.2) zm) yw
  refine ⟨p,q,(e₀ p).1.mpr lp,(e₀ q).2.mpr uq,?_⟩
  intro L U d lo' hi' a' b'
  obtain ⟨r,s,g,t,⟨lr,us,⟨T,dt,st,ct,tg,tt'⟩,gt,j'⟩,_⟩ := k.1 _ _ d lo' hi'
  obtain ⟨x,ax,xb,px,xq,rx,xs⟩ := common ab d lo' hi' a' b' lr us
  have z := i x ax xb px xq
  have r' := j' x ax xb rx xs
  have mt := overlap o x m t ⟨ax,xb,n,z⟩ ⟨g,r'⟩
  have gn := overlap o x g n ⟨ax,xb,t,r'⟩ ⟨m,z⟩
  have lg : le l g := by
    apply order
    intro bad
    have gap' := CutMesh.left hj (weak bad) (CutMesh.right hj (weak vn) e)
    exact (RelationalTail.split gap' t).elim gt (fun e' => mn (CutMesh.left hj' mt e'))
  have tu : le t u := by
    apply order
    intro bad
    have gap' := CutMesh.right hj (weak bad) (CutMesh.left hj (weak mw) f)
    exact (RelationalTail.split gap' g).elim (fun e' => mn (CutMesh.right hj' gn e')) gt
  exact ⟨T,dt,st,ct,CleanCut.lower_closed lg tg,CleanCut.upper_closed tu tt'⟩

#print axioms common
#print axioms transfer

theorem supplied (h : Charts D a b) (c : Core L U)
    (lo' : ∀ t, lt t a → L t) (hi' : ∀ t, lt b t → U t) :
    ∃ Y, D L U Y ∧ Ready Y := by
  obtain ⟨_,_,_,_,_,_,_,Y,dy,sy,cy,_⟩ := (h 1 (positive 0)).1 _ _ c lo' hi'
  exact ⟨Y,dy,sy,cy⟩

theorem criterion (ab : le a b) (o : Ordered D D a b) :
    Charts D a b ↔ Pointwise D a b := by
  refine ⟨?_,charts⟩
  intro h L U c left right
  obtain ⟨p,pa⟩ := (rat a).left
  obtain ⟨q,bq⟩ := (rat b).right
  let x : CutHost.Point := ⟨L,U,c,⟨p,left _ pa⟩,⟨q,right _ bq⟩⟩
  have e := (name_exact x).2.2
  obtain ⟨Y,dy,sy⟩ := supplied h c left right
  exact ⟨name x,Y,e,sy.1,sy.2,transfer ab o h c left right e dy sy⟩

theorem continuous (ab : le a b) (o : Ordered D D a b) (h : Charts D a b)
    (cx : Center a b X) (dy : D (Lower X) (Upper X) Y) (sy : Ready Y) :
    Continuous D a b X Y :=
  transfer ab o h (MetricChart.core cx.1 cx.2.1) cx.2.2.1 cx.2.2.2
    (fun _ => ⟨Iff.rfl,Iff.rfl⟩) dy sy

-- A single supplied assignment at the center works for all accuracies.
-- The radius precedes the choice of either independently named endpoint.
theorem forward (ab : lt a b) (bar : Bar a b) (o : Ordered D D a b)
    (h : Charts D a b) (cx : Center a b X) :
    let A := acc (frame ab bar o h)
    ∃ Y, D (Lower X) (Upper X) Y ∧ Ready Y ∧
      ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ U V, Center a b U → Center a b V →
        Close m X U → Close m X V → Apart U V →
        Ready (A U) ∧ Ready (A V) ∧ Ready (rate U (A U) V (A V)) ∧
        Close k Y (rate U (A U) V (A V)) := by
  obtain ⟨Y,dy,sy⟩ := supplied h (MetricChart.core cx.1 cx.2.1) cx.2.2.1 cx.2.2.2
  exact ⟨Y,dy,sy,fun _ hk => IntrinsicReal.metric (weak ab) (frame ab bar o h)
    (continuous (weak ab) o h cx dy sy) cx.1 sy hk⟩

#print axioms supplied
#print axioms criterion
#print axioms continuous
#print axioms forward
end IntrinsicCharts
