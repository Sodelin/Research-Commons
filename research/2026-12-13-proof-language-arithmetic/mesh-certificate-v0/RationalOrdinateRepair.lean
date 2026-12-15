import CompletedLocalGauge
import SpikeSpanActivity
set_option autoImplicit false
namespace RationalOrdinateRepair
open ModulusZone (Value)
open CutHost (Point rat)
open CutAudit (lt)
open WindowSlope (le area)
open SignedOrderCore PairArithmetic
open RationalDensity (Graph)
open AdjacentSplice (Same same_trans)
open RelationalTail (Sep)
open ClosureTag (Inside)
open MovingWindow (Near)
open LocalGaugeCancellation (Local)
open CompletedLocalGauge (PrimitiveLaw Completed)
open CompletedPacket (increment)
open RealGrid (guess)
open RealWindow (Span)
open Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs (fixed_iff joint_iff)
variable {G : Graph} {P : Value → Value} {a b x y t v p q : Value} {T V : Point}

def RationalTags (G : Graph) (P : Value → Value) (a b : Value) :=
  ∀ t v, le a t → le t b → G t v → ∀ j : Int, 0<j → ∃ m : Nat, Local P a b j t v m

private theorem span_bounds (s : Span a b (rat x) (rat y)) : le a x ∧ lt x y ∧ le y b := by
  have o := CutHost.embed.mp s.2.1
  constructor
  · apply order
    intro q
    obtain ⟨w,wa,xw⟩ := (rat x).core.right a q
    exact (rat x).core.apart w (s.1 w wa) xw
  refine ⟨o,?_⟩
  apply order
  intro q
  obtain ⟨w,bw,wy⟩ := (rat y).core.left b q
  exact (rat y).core.apart w wy (s.2.2 w bw)

private theorem grow {k j : Int} (h : 0<j) : k≤k+j := by
  have t := orderJoin (refl k) (weak h)
  rw [Int.add_zero] at t
  exact t

theorem probe (ab : lt a b) (at' : le a t) (tb : le t b) (pt : lt p t) (tq : lt t q) (m : Nat) :
    ∃ x y, le a x ∧ lt x y ∧ le y b ∧ lt p x ∧ lt y q ∧
      le x t ∧ le t y ∧ Near (MixedMesh.stage m) x t ∧ Near (MixedMesh.stage m) t y := by
  have ins : Inside a b (rat t) :=
    ⟨fun _ e=>TubePatch.smaller e at',fun _ e=>TubePatch.larger tb e⟩
  have f := fixed_iff.mpr (joint_iff.mpr ⟨ab,ins⟩)
  obtain ⟨k,hk,s⟩ := MetricChart.slack (RealGrid.supply (rat t))
    (RealGrid.lower (X:=rat t) pt) (RealGrid.upper (X:=rat t) tq)
  let n := k+MixedMesh.stage m
  have hs := positive m
  have hn : 0<n := tri hk (grow hs)
  have gn : k≤n := grow hs
  have gm : MixedMesh.stage m≤n := by unfold n;rw [comm];exact grow hk
  obtain ⟨z,span,⟨o,h⟩⟩ := f n hn
  have cut : MetricChart.Close k (guess (rat t)) (guess (rat z)) :=
    ⟨o,fun x y hx hy=>FiniteModulusSum.monotone hk gn (h x y hx hy)⟩
  have e := s _ cut
  have pz := (RealGrid.tests (rat z) p).1.mp e.1
  have zq := (RealGrid.tests (rat z) q).2.mp e.2
  have tz := FiniteModulusSum.monotone hs gm (h t z (RealGrid.fixed t o) (RealGrid.fixed z o))
  have tt : Near (MixedMesh.stage m) t t :=
    let f := fun h=>noLt (refl _) (RelationalTail.pos hs h);⟨f,f⟩
  cases span with
  | inl zz =>
    obtain ⟨az,zt,tb⟩ := span_bounds zz
    exact ⟨z,t,az,zt,tb,pz,tq,weak zt,refl _,⟨tz.2,tz.1⟩,tt⟩
  | inr zz =>
    obtain ⟨at',tz',zb⟩ := span_bounds zz
    exact ⟨t,z,at',tz',zb,pt,zq,refl _,weak tz',tt,tz⟩

private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have q := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at q
  exact q

/-- Only one exact secant witness per neighborhood/accuracy is needed.
    It need not be tagged or straddle the rational ordinate's site. -/
def RationalSamples (G : Graph) (P : Value → Value) (a b : Value) :=
  ∀ t v, le a t → le t b → G t v → ∀ k : Int, 0<k → ∀ p q, lt p t → lt t q →
    ∃ x y c, le a x ∧ lt x y ∧ le y b ∧ lt p x ∧ lt y q ∧
      Same (area x y c) (increment P x y) ∧ Near k c v

theorem samples (ab : lt a b) (r : RationalTags G P a b) : RationalSamples G P a b := by
  intro t v at' tb g k hk p q pt tq
  obtain ⟨m,local'⟩ := r t v at' tb g k hk
  obtain ⟨x,y,ax,xy,yb,px,yq,xt,ty,tx,yt⟩ := probe ab at' tb pt tq m
  obtain ⟨c,e,close⟩ := local' x y ax xy yb xt ty tx yt
  exact ⟨x,y,c,ax,xy,yb,px,yq,e,close⟩

theorem sampled_law (r : RationalSamples G P a b) (h : PrimitiveLaw P a b T V) :
    WindowFTC.Law G a b T V := by
  intro l u vl vu
  obtain ⟨l',ll,vl'⟩ := V.core.left _ vl
  obtain ⟨u',uu,vu'⟩ := V.core.right _ vu
  obtain ⟨p,q,tp,tq,f⟩ := h l' u' vl' vu'
  refine ⟨p,q,tp,tq,?_⟩
  intro t v at' tb pt tq g
  let i := l.d*l'.d
  let j := u'.d*u.d
  have hi : 0<i := mulPos l.pos l'.pos
  have hj : 0<j := mulPos u'.pos u.pos
  let k := i+j
  have hk : 0<k := tri hi (grow hj)
  have ip := grow (k:=i) hj
  have jp : j≤k := by unfold k;rw [comm];exact grow hi
  obtain ⟨x,y,c,ax,xy,yb,px,yq,e,close⟩ := r t v at' tb g k hk p q pt tq
  obtain ⟨d,g,ld,du⟩ := f x y ax xy yb px yq
  have cd := same_trans ((RawRatio.rising_iff xy).mpr e) ((RawRatio.rising_iff xy).mpr g).symm
  have cn : Near k d v :=
    ⟨fun h=>close.1 (GaugeReplay.carrySep cd.symm rfl h),fun h=>close.2 (GaugeReplay.carrySep rfl cd.symm h)⟩
  constructor
  · apply order
    intro e
    have f := CutMesh.left hi (weak e) (CutMesh.right hi ld (gapSep ll))
    exact cn.2 (tri f (rightScale ((gap _ _).mp (RelationalTail.pos hi f)) ip))
  · apply order
    intro e
    have f := CutMesh.right hj (weak e) (CutMesh.left hj du (gapSep uu))
    exact cn.1 (tri f (rightScale ((gap _ _).mp (RelationalTail.pos hj f)) jp))

theorem law (ab : lt a b) (r : RationalTags G P a b) (h : PrimitiveLaw P a b T V) :
    WindowFTC.Law G a b T V := sampled_law (samples ab r) h

theorem completed (h : RationalSamples G P a b)
    (p : ∀ T, Inside a b T → ∃ V,PrimitiveLaw P a b T V) : Completed G P a b := by
  intro T d
  obtain ⟨V,v⟩ := p T d
  exact ⟨V,sampled_law h v,v⟩

theorem exact_sampled (g : OrdinaryFreeSeam.Integrates G a b) (h : RationalSamples G P a b)
    (p : ∀ T, Inside a b T → ∃ V,PrimitiveLaw P a b T V) (bar : GaugeBar.Bar a b) :
    RationalCancellationTransfer.RationalExact G a b (increment P) :=
  CompletedLocalGauge.rational g (completed h p) bar

theorem exact (g : OrdinaryFreeSeam.Integrates G a b) (h : RationalTags G P a b)
    (p : ∀ T, Inside a b T → ∃ V,PrimitiveLaw P a b T V) (bar : GaugeBar.Bar a b) :
    RationalCancellationTransfer.RationalExact G a b (increment P) :=
  exact_sampled g (samples (OrdinaryTag.supply.mp g.1).1 h) p bar

theorem represented (g : OrdinaryFreeSeam.Integrates G a b) (h : RationalSamples G P a b)
    (p : ∀ T, Inside a b T → ∃ V,PrimitiveLaw P a b T V) (bar : GaugeBar.Bar a b)
    {X Y : Point} (s : Span a b X Y)
    (cx : RelationalTail.Cauchy (RationalCancellationTransfer.image P a b X))
    (cy : RelationalTail.Cauchy (RationalCancellationTransfer.image P a b Y)) :
    NamedGraph.Agree (RealWindow.readings G a b X Y)
      (PrimitiveIncrement.difference (RationalCancellationTransfer.image P a b Y)
        (RationalCancellationTransfer.image P a b X)) :=
  CompletedLocalGauge.represented g (completed h p) bar s cx cy

#print axioms represented
#print axioms probe
#print axioms samples
#print axioms sampled_law
#print axioms exact_sampled
#print axioms law
#print axioms completed
#print axioms exact
end RationalOrdinateRepair
