import IntrinsicMetric
import IntrinsicZero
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

def Frame (D : Assignment) (a b : Value) :=
  ∀ x y, le a x → le x y → le y b → Bar x y ∧ Ordered D D x y ∧ Integrable D x y

def val (r : Frame D a b) (x : Value) (ax : le a x) (xb : le x b) : Family :=
  value (r a x (refl _) ax xb).2.2

theorem ready (r : Frame D a b) (x : Value) (ax : le a x) (xb : le x b) :
    Ready (val r x ax xb) :=
  let e := name_exact (point (r a x (refl _) ax xb).2.2)
  ⟨e.1,e.2.1⟩

-- All rational approximations to the abscissa and accumulation.
-- No selector or assumed extension function at completed points.
def acc (r : Frame D a b) (U : Family) : Family :=
  fun n f => ∃ x, ∃ ax : le a x, ∃ xb : le x b,
    Close (Int.ofNat n+1) U (constant x) ∧
    Close (Int.ofNat n+1) (val r x ax xb) (constant f)

theorem every (ab : le a b) (r : Frame D a b) (u : Center a b U) (n : Nat) :
    ∃ f, acc r U n f := by
  obtain ⟨x,ax,xb,c⟩ := NamedContinuity.approximate ab u (positive n)
  have d := ready r x ax xb
  obtain ⟨i,t⟩ := RateGate.tube d (positive n)
  obtain ⟨f,hf⟩ := d.1 i
  exact ⟨f,x,ax,xb,c,t f hf⟩

theorem supply (ab : le a b) (r : Frame D a b) (u : Center a b U) : Supply (acc r U) :=
  fun i => let ⟨f,g⟩ := every ab r u i; ⟨f,i,Nat.le_refl _,g⟩

private theorem double (hk : 0<k) : 0<2*k := mulPos (positive 1) hk
private theorem joint (hk : 0<k) (hm : 0<m) :
    ∃ j : Int, 0<j ∧ ∀ X Y, Close j X Y → Close k X Y ∧ Close m X Y := by
  have u := orderJoin (refl k) (weak hm)
  rw [Int.add_zero] at u
  have v := orderJoin (refl m) (weak hk)
  rw [Int.add_zero,comm m] at v
  exact ⟨_,tri hk u,fun _ _ e => ⟨NamedContinuity.clip hk u e,NamedContinuity.clip hm v e⟩⟩

private theorem embed (s : Supply X) (h : Close (Int.ofNat n+1) X Y) :
    ∃ j, ∀ y, Late Y j y → Late (envelope X) n y := by
  obtain ⟨j,f⟩ := h
  obtain ⟨x,u⟩ := s (n+j)
  exact ⟨j,fun y v => ⟨n,Nat.le_refl _,x,lower_cutoff (Nat.le_add_right _ _) u,
    f x y (lower_cutoff (Nat.le_add_left _ _) u) v⟩⟩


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


theorem rational (r : Frame D a b) (h : Continuous D a b X Y)
    (sx : Supply X) (sy : Ready Y) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ x y, ∀ ax : le a x, ∀ xb : le x b, ∀ ay : le a y, ∀ yb : le y b,
      Close m X (constant x) → Close m X (constant y) →
      Apart (constant x) (constant y) →
      let Q := rate (constant x) (val r x ax xb) (constant y) (val r y ay yb)
      Ready Q ∧ Close k Y Q := by
  obtain ⟨m,p,g⟩ := IntrinsicSlope.metric h sx sy.1 sy.2 hk
  refine ⟨m,p,?_⟩
  intro x y ax xb ay yb cx cy d
  refine ⟨RateGate.quotient (fixed x) (ready r x ax xb) (fixed y) (ready r y ay yb) d,?_⟩
  rcases (SignedQuotient.direction (fixed x).1 (fixed x).2).mp d with lo|hi
  · obtain ⟨k',p',i,t⟩ := lo
    have yx : lt y x := RelationalTail.pos p' (t x ⟨i,Nat.le_refl _,rfl⟩)
    obtain ⟨b1,o1,i1⟩ := r a y (refl _) ay yb
    obtain ⟨b2,o2,i2⟩ := r y x ay (weak yx) xb
    exact (g y x ay xb yx cy cx b1 b2 o1 o2 i1 i2 (r a x (refl _) ax xb).2.2).2.2
  obtain ⟨k',p',i,t⟩ := hi
  have xy : lt x y := RelationalTail.pos p' (t x ⟨i,Nat.le_refl _,rfl⟩)
  obtain ⟨b1,o1,i1⟩ := r a x (refl _) ax xb
  obtain ⟨b2,o2,i2⟩ := r x y ax (weak xy) yb
  exact (g x y ax yb xy cx cy b1 b2 o1 o2 i1 i2 (r a y (refl _) ay yb).2.2).2.1

#print axioms supply
#print axioms rational

private theorem sub {F G : Family} (e : ∀ i z, Late F i z → Late G i z)
    (h : Close k Y G) : Close k Y F := by
  obtain ⟨n,f⟩ := h
  exact ⟨n,fun _ _ x y => f _ _ x (e _ _ y)⟩

theorem extend (ab : le a b) (r : Frame D a b) (h : Continuous D a b X Y)
    (sx : Supply X) (sy : Ready Y) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ U V, Center a b U → Center a b V →
      Close m X U → Close m X V → Apart U V →
      Cauchy (acc r U) → Cauchy (acc r V) →
      Ready (rate U (acc r U) V (acc r V)) ∧ Close k Y (rate U (acc r U) V (acc r V)) := by
  obtain ⟨m,p,g⟩ := rational r h sx sy (double (double hk))
  refine ⟨_,double p,?_⟩
  intro U V u v cu cv d cf cg
  have sf := supply ab r u
  have sg := supply ab r v
  refine ⟨RateGate.quotient ⟨u.1,u.2.1⟩ ⟨sf,cf⟩ ⟨v.1,v.2.1⟩ ⟨sg,cg⟩ d,?_⟩
  have ap : Apart (envelope U) (envelope V) := by
    obtain ⟨t,p',bad⟩ := d
    refine ⟨t,p',?_⟩
    rintro ⟨n,q⟩
    exact bad ⟨n,fun _ _ a' b' => q _ _ (includeLate a') (includeLate b')⟩
  have w := (NamedSecant.quotient (includeSupply u.1) (stable u.1 u.2.1) sf cf
    (includeSupply v.1) (stable v.1 v.2.1) sg cg ap).2
  apply sub (G:=rate (envelope U) (acc r U) (envelope V) (acc r V))
  · intro i z hz
    obtain ⟨_,_,_,_,x1,x2,x3,x4,ne,eq⟩ := SignedQuotient.late.mp hz
    exact SignedQuotient.late.mpr ⟨_,_,_,_,includeLate x1,x2,includeLate x3,x4,ne,eq⟩
  apply RateContinuity.upgrade hk sy.2 w
  intro bad
  apply bad
  intro i
  obtain ⟨t,ht,sep⟩ := d
  obtain ⟨j,hj,both⟩ := joint (double p) (double (double ht))
  obtain ⟨x,ax,xb,x1,x2⟩ := NamedContinuity.both ab u hj (positive i)
  obtain ⟨y,ay,yb,y1,y2⟩ := NamedContinuity.both ab v hj (positive i)
  obtain ⟨cx,dx⟩ := both _ _ x1
  obtain ⟨cy,dy⟩ := both _ _ y1
  have sep' : Apart (constant x) (constant y) := by
    refine ⟨_,double (double ht),fun e => sep ?_⟩
    exact join (fixed y).1 (join (fixed x).1 dx e)
      (join (fixed y).1 (NamedContinuity.close_of_agree ⟨(fixed y).2,(fixed y).2⟩
        (double (double ht))) (reverse dy))
  obtain ⟨sq,⟨n,near⟩⟩ := g x y ax xb ay yb (join u.1 cu cx) (join v.1 cv cy) sep'
  obtain ⟨j1,f⟩ := RateGate.tube (ready r x ax xb) (positive i)
  obtain ⟨j2,b'⟩ := RateGate.tube (ready r y ay yb) (positive i)
  let N := n+(j1+j2)
  obtain ⟨z,hz⟩ := sy.1 (i+n)
  obtain ⟨q,hq⟩ := sq.1 N
  refine ⟨z,q,lower_cutoff (Nat.le_add_right _ _) hz,?_,
    near _ _ (lower_cutoff (Nat.le_add_left _ _) hz)
      (lower_cutoff (Nat.le_add_right _ _) hq)⟩
  obtain ⟨_,f',_,g',⟨_,_,tx⟩,ff,⟨_,_,ty⟩,gg,ne,eq⟩ := SignedQuotient.late.mp hq
  change _=x at tx
  change _=y at ty
  rw [tx,ty] at ne eq
  obtain ⟨ix,ex⟩ := embed u.1 x2
  obtain ⟨iy,ey⟩ := embed v.1 y2
  have o1 : j1≤N := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have o2 : j2≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  exact SignedQuotient.late.mpr ⟨x,f',y,g',ex x ⟨ix,Nat.le_refl _,rfl⟩,
    ⟨i,Nat.le_refl _,x,ax,xb,x2,f _ (lower_cutoff o1 ff)⟩,ey y ⟨iy,Nat.le_refl _,rfl⟩,
    ⟨i,Nat.le_refl _,y,ay,yb,y2,b' _ (lower_cutoff o2 gg)⟩,ne,eq⟩

#print axioms extend
end IntrinsicReal
