import IntrinsicReal
set_option autoImplicit false
namespace IntrinsicReal
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open RelationalTail (Family Supply Cauchy Lower Upper Late lower_cutoff Sep)
open WindowSlope (le area)
open NamedGraph (constant Agree)
open CutAudit (lt)
open IntrinsicGauge (Assignment)
open GaugeComparison (Ordered)
open GaugeBar (Bar)
open IntrinsicSeam (point)
open GaugeCauchy (Integrable)
open IntrinsicSlope (value Continuous)
open CutHost (name_exact)
open RateGate (Ready)
open SignedQuotient (rate Apart)
open MetricChart (Close)
open NamedContinuity (Center join reverse)
open NamedSecant (envelope includeLate stable includeSupply)
open MovingWindow (Near)
variable {a b x y z : Value} {k m : Int} {D : Assignment} {X Y U V F G : Family} {n : Nat}


open AdjacentSplice (Same)
open MovingWindow (atom)
open EndpointMotion (add)
private theorem double (hk : 0<k) : 0<2*k := mulPos (positive 1) hk
private theorem joint (hk : 0<k) (hm : 0<m) :
    ∃ j : Int, 0<j ∧ ∀ X Y, Close j X Y → Close k X Y ∧ Close m X Y := by
  have u := orderJoin (refl k) (weak hm)
  rw [Int.add_zero] at u
  have v := orderJoin (refl m) (weak hk)
  rw [Int.add_zero,comm m] at v
  exact ⟨_,tri hk u,fun _ _ e => ⟨NamedContinuity.clip hk u e,NamedContinuity.clip hm v e⟩⟩


private theorem fixed (x : Value) : Supply (constant x) ∧ Cauchy (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,?_⟩
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,e⟩ ⟨_,_,d⟩ h
  change y=x at e
  change z=x at d
  subst y z
  exact noLt (refl _) (RelationalTail.pos hk h)



private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have w := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w

private theorem apart (h : lt x y) : SignedQuotient.Apart (constant x) (constant y) := by
  refine ⟨_,mulPos x.pos y.pos,?_⟩
  rintro ⟨n,w⟩
  exact (w x y ⟨n,Nat.le_refl _,rfl⟩ ⟨n,Nat.le_refl _,rfl⟩).1 (gapSep h)



private theorem zero (l : Value) : add (atom 0) l=l := by
  have ex {r s : Value} (i : r.v=s.v) (j : r.d=s.d) : r=s := by
    cases r;cases s;dsimp only at i j;cases i;cases j;rfl
  apply ex <;> dsimp only [atom,add,AdjacentSplice.plus]
  · rw [zeroTimes,comm,Int.add_zero,timesComm _ 1,Int.one_mul]
  exact Int.one_mul _

-- Direct arithmetic normalization of IntrinsicZero's degenerate case.
namespace Degenerate
open IntrinsicGauge
open ModulusZone (Value)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same delta)
open MovingWindow (atom)
open RelationalTail (Sep)
variable {x y z a b p : Value} {A : Gauge} {D : Assignment} {k : Int}

private theorem trans (h : le x y) (g : le y z) : le x z := by
  have f := scale z.pos h
  have q := scale x.pos g
  apply unscale y.pos
  simp only [slide,switch,timesComm] at f q ⊢
  exact tri f q

private theorem strict (h : lt x y) (g : le y z) : lt x z := by
  have f := ltScale z.pos h
  have q := scale x.pos g
  apply ltUnscale y.pos
  simp only [slide,switch,timesComm] at f q ⊢
  exact tri f q

private theorem eqle (h : Same x y) : le x y := by
  unfold le
  rw [show x.v*y.d=y.v*x.d from h]
  exact refl _

private theorem monotone {l u : Value} (s : Sum A a b k x y l u) : le x y := by
  induction s with
  | leaf _ xy => exact xy
  | join _ _ g q => exact trans g q

private theorem zero_sum {l u : Value} (s : Sum A a b k x y l u) (e : Same x y) :
    l.v = 0 ∧ u.v = 0 := by
  induction s with
  | @leaf x y L U p q l u _ _ _ _ _ _ _ _ _ _ _ _ =>
    have h : delta y x = 0 := by
      unfold delta
      rw [show x.v*y.d=y.v*x.d from e,diag]
    constructor <;> dsimp only [area] <;> rw [h,zeroTimes]
  | @join x m y l u i o left right h g =>
    have f : Same x m := anti (monotone left) (trans (monotone right) (eqle e.symm))
    have j : Same m y := anti (monotone right) (trans (eqle e.symm) (monotone left))
    have lz := h f
    have rz := g j
    constructor <;> dsimp only [EndpointMotion.add,AdjacentSplice.plus]
    · rw [lz.1,rz.1,zeroTimes,zeroTimes,Int.add_zero]
    rw [lz.2,rz.2,zeroTimes,zeroTimes,Int.add_zero]

private theorem strict_right (h : le x y) (g : lt y z) : lt x z := by
  have f := scale z.pos h
  have q := ltScale x.pos g
  apply ltUnscale y.pos
  simp only [slide,switch,timesComm] at f q ⊢
  exact weakStrict f q

private theorem admitted (e : Same a b) (f : Cover D a b A) (hk : 0<k) :
    ∃ l u, Sum A a b k a b l u := by
  obtain ⟨L,U,c,lo,hi⟩ := PointCoherence.rational a
  have hc : ∀ t, lt b t → U t := fun t h => (hi t).mpr (strict_right (eqle e) h)
  obtain ⟨p,q,l,u,w,lw,uw,_⟩ := f.1 L U c (fun t v => (lo t).mpr v) hc
  refine ⟨_,_,Sum.leaf (refl _) (eqle e) (refl _) ?_ c (fun t v => (lo t).mpr v)
    hc w ((lo p).mp lw) (strict_right (eqle e.symm) ((hi q).mp uw)) ?_ ?_⟩
  · intro bad
    exact noLt (eqle e.symm) (RelationalTail.pos hk bad)
  · exact fun z => noLt (refl _) ((hi a).mp z)
  · exact fun z => noLt (eqle e) ((lo b).mp z)

private theorem to_zero {q : Value} (h : q.v=0) : Same q (atom 0) := by
  change q.v*1=0*q.d
  rw [h,zeroTimes,zeroTimes]

private theorem exact_zero (e : Same a b) (f : Cover D a b A) :
    (Low D a b p ↔ lt p (atom 0)) ∧ (High D a b p ↔ lt (atom 0) p) := by
  constructor
  · constructor
    · rintro ⟨r,pr,B,k,hk,g,test⟩
      obtain ⟨l,u,s⟩ := admitted e g hk
      have z := to_zero (zero_sum s e).1
      exact strict pr (trans (test l u s) (eqle z))
    · intro h
      exact ⟨atom 0,h,A,1,positive 0,f,fun l u s => eqle (to_zero (zero_sum s e).1).symm⟩
  · constructor
    · rintro ⟨r,rp,B,k,hk,g,test⟩
      obtain ⟨l,u,s⟩ := admitted e g hk
      have z := to_zero (zero_sum s e).2
      have step (e : le (atom 0) r) : lt (atom 0) p := by
        have f := scale p.pos e
        have q := ltScale (atom 0).pos rp
        apply ltUnscale r.pos
        simp only [slide,switch,timesComm] at f q ⊢
        exact weakStrict f q
      exact step (trans (eqle z.symm) (test l u s))
    · intro h
      exact ⟨atom 0,h,A,1,positive 0,f,fun l u s => eqle (to_zero (zero_sum s e).2)⟩


end Degenerate
theorem same (r : Frame D a b) (ax : le a x) (xb : le x b) (ay : le a y) (yb : le y b)
    (e : Same x y) : Agree (val r x ax xb) (val r y ay yb) := by
  have xy : le x y := by unfold le;rw [show _=_ from e];exact refl _
  obtain ⟨b1,o1,i1⟩ := r a x (refl _) ax xb
  obtain ⟨b2,o2,i2⟩ := r x y ax xy yb
  obtain ⟨_,_,_,_,_,_,c,_⟩ := i2.2.1
  have z := IntrinsicSlope.increment ax xy b1 b2 o1 o2 i1 i2 (r a y (refl _) ay yb).2.2
  have f := ready r x ax xb
  have g := ready r y ay yb
  have a' := PrimitiveIncrement.supply g.1 f.1
  have t := fixed (atom 0)
  have w := RationalAnchor.strict (F:=constant (atom 0)) (q:=atom 0)
    (fun n => ⟨_,⟨n,Nat.le_refl _,rfl⟩,rfl⟩) t.2
  have ag := (RelationalTail.same_iff a' t.1 (PrimitiveIncrement.below g.2 f.2) t.2).mpr
    (fun p => (z p).1.trans ((Degenerate.exact_zero (p:=p) e c).1.trans (w p).1.symm))
  constructor
  · intro k hk
    obtain ⟨n,u⟩ := ag.2 k hk
    refine ⟨n,?_⟩
    intro l m hl hm bad
    exact u _ _ ⟨n,Nat.le_refl _,rfl⟩ (PrimitiveIncrement.late.mpr ⟨m,l,hm,hl,rfl⟩)
      (CutHost.moveU.mpr (by rw [zero];exact bad))
  intro k hk
  obtain ⟨n,u⟩ := ag.1 k hk
  refine ⟨n,?_⟩
  intro m l hm hl bad
  exact u _ _ (PrimitiveIncrement.late.mpr ⟨m,l,hm,hl,rfl⟩) ⟨n,Nat.le_refl _,rfl⟩
    (CutHost.moveL.mpr (by rw [zero];exact bad))

#print axioms same

theorem local_bound (r : Frame D a b) (h : Continuous D a b X Y)
    (sx : Supply X) (sy : Ready Y) :
    ∃ m : Int, 0<m ∧ ∀ k : Int, 0<k → ∃ d : Int, 0<d ∧
    ∀ x y, ∀ ax : le a x, ∀ xb : le x b, ∀ ay : le a y, ∀ yb : le y b,
      Close m X (constant x) → Close m X (constant y) →
      Close d (constant x) (constant y) → Close k (val r x ax xb) (val r y ay yb) := by
  obtain ⟨K,hK,lo,hi⟩ := RateContinuity.limits sy.1 sy.2
  obtain ⟨i,hi',s⟩ := MetricChart.slack sy.1 lo hi
  obtain ⟨m,p,g⟩ := rational r h sx sy hi'
  refine ⟨m,p,?_⟩
  intro k hk
  have hq := double (double hk)
  refine ⟨_,mulPos hq hK,?_⟩
  intro x y ax xb ay yb cx cy n
  have rule (sep : Apart (constant x) (constant y)) :
      Close k (val r x ax xb) (val r y ay yb) := by
    obtain ⟨sq,t⟩ := g x y ax xb ay yb cx cy sep
    obtain ⟨⟨_,v,j,w⟩,⟨_,v',j',w'⟩⟩ := s _ t
    apply RateContinuity.upgrade hk (ready r x ax xb).2 (ready r y ay yb).2
    intro bad
    apply bad
    intro i'
    obtain ⟨z,hz⟩ := sq.1 (i'+(j+j'))
    have hz' := lower_cutoff (Nat.le_add_left _ _) hz
    have l := RelationalTail.pos v (w _ (lower_cutoff (Nat.le_add_right _ _) hz'))
    have u := RelationalTail.pos v' (w' _ (lower_cutoff (Nat.le_add_left _ _) hz'))
    obtain ⟨_,f,_,g',rx,hf,ry,hg,_,eq⟩ :=
      SignedQuotient.late.mp (lower_cutoff (Nat.le_add_right _ _) hz)
    obtain ⟨_,_,ex⟩ := rx
    obtain ⟨_,_,ey⟩ := ry
    change _=x at ex
    change _=y at ey
    rw [ex,ey] at eq
    obtain ⟨b',c⟩ := n
    exact ⟨f,g',hf,hg,RateContinuity.pull hq eq ⟨weak l,weak u⟩
      (c x y ⟨b',Nat.le_refl _,rfl⟩ ⟨b',Nat.le_refl _,rfl⟩)⟩
  by_cases e : x.v*y.d<y.v*x.d
  · exact rule (apart e)
  by_cases d : y.v*x.d<x.v*y.d
  · obtain ⟨j,hj,t⟩ := apart (x:=y) (y:=x) d
    exact rule ⟨j,hj,fun f => t (reverse f)⟩
  exact NamedContinuity.close_of_agree (same r ax xb ay yb (anti (order d) (order e))) hk

#print axioms local_bound
private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _


private theorem threshold (hk : 0<k) :
    ∃ i, ∀ n : Nat, i≤n → ∀ X Y, Close (Int.ofNat n+1) X Y → Close k X Y := by
  obtain ⟨i,e⟩ := oneRep hk
  exact ⟨i,fun n w _ _ => NamedContinuity.clip hk (e.symm ▸ castLe (Nat.succ_le_succ w))⟩

theorem coherent (r : Frame D a b) (h : Continuous D a b X Y)
    (sx : Supply X) (sy : Ready Y) :
    ∃ m : Int, 0<m ∧ ∀ U, Center a b U → Close m X U → Cauchy (acc r U) := by
  obtain ⟨m,hm,f⟩ := local_bound r h sx sy
  refine ⟨_,double hm,?_⟩
  intro U u xu k hk
  have p := double (double hk)
  obtain ⟨d,hd,g⟩ := f _ p
  obtain ⟨i,hi,split⟩ := joint (double hm) (double hd)
  obtain ⟨n,t⟩ := threshold hi
  obtain ⟨j,w⟩ := threshold p
  obtain ⟨q,o⟩ := threshold (double hk)
  let N := n+(j+q)
  have step {z : Value} (z' : Late (acc r U) N z) :
      ∃ x, ∃ ax : le a x, ∃ xb : le x b, Close m X (constant x) ∧
        Close (2*d) U (constant x) ∧ Close (2*(2*k)) (val r x ax xb) (constant z) ∧
        Close (2*k) (val r x ax xb) (constant z) := by
    obtain ⟨a',na,x,ax,xb,rx,rz⟩ := z'
    obtain ⟨e1,e2⟩ := split _ _ (t _ (Nat.le_trans (Nat.le_add_right _ _) na) _ _ rx)
    have jq := Nat.le_trans (Nat.le_add_left _ _) na
    exact ⟨x,ax,xb,join u.1 xu e1,e2,w _ (Nat.le_trans (Nat.le_add_right _ _) jq) _ _ rz,
      o _ (Nat.le_trans (Nat.le_add_left _ _) jq) _ _ rz⟩
  refine ⟨N,?_⟩
  intro z v hz hv
  obtain ⟨x,ax,xb,cx,ux,ff,_⟩ := step hz
  obtain ⟨y,ay,yb,cy,uy,_,gg⟩ := step hv
  have e := g x y ax xb ay yb cx cy (join u.1 (reverse ux) uy)
  obtain ⟨p',v'⟩ := join (ready r y ay yb).1
    (join (ready r x ax xb).1 (reverse ff) e) gg
  exact (v' z v ⟨p',Nat.le_refl _,rfl⟩ ⟨p',Nat.le_refl _,rfl⟩).2

#print axioms coherent

theorem metric (ab : le a b) (r : Frame D a b) (h : Continuous D a b X Y)
    (sx : Supply X) (sy : Ready Y) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ U V, Center a b U → Center a b V →
      Close m X U → Close m X V → Apart U V →
      Ready (acc r U) ∧ Ready (acc r V) ∧
      Ready (rate U (acc r U) V (acc r V)) ∧ Close k Y (rate U (acc r U) V (acc r V)) := by
  obtain ⟨i,p,f⟩ := coherent r h sx sy
  obtain ⟨j,q,g⟩ := extend ab r h sx sy hk
  obtain ⟨m,t,both⟩ := joint p q
  refine ⟨m,t,?_⟩
  intro U V u v xu xv ap
  obtain ⟨a1,a2⟩ := both _ _ xu
  obtain ⟨b1,b2⟩ := both _ _ xv
  have e := f U u a1
  have d := f V v b1
  exact ⟨⟨supply ab r u,e⟩,⟨supply ab r v,d⟩,g U V u v a2 b2 ap e d⟩

#print axioms metric
end IntrinsicReal
