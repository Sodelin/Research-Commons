import SignedQuotient
set_option autoImplicit false
namespace RateContinuity
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Lower Upper Late lower_cutoff Sep)
open SignedOrderCore PairArithmetic
open AnchoredMean (Up)
open WindowSlope (area le)
open CutAudit (lt Core)
open NamedGraph (constant Agree)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same delta)
open ReverseLocal (atPoint)
open PrimitiveRate (formed)
open MovingWindow (atom Near)
open MetricChart (Close)
variable {X Y F G M : Family} {l u x y z a b f g : Value} {k m : Int}

private theorem expand (e : Same (area x y z) (add g (neg f))) (s : Sep k f g) :
    Sep k (area x x z) (area x y z) := by
  change (area x y z).v*(g.d*f.d)=(g.v*f.d+(-f.v)*g.d)*(area x y z).d at e
  rw [timesComm (-f.v),timesNeg,timesComm g.d f.v,←Int.sub_eq_add_neg] at e
  have p := scale (area x y z).pos s
  rw [timesComm _ (k*_ ),slide k,←e,←slide k,timesComm f.d g.d,
    timesComm _ (g.d*f.d),timesComm _ (g.d*f.d)] at p
  have t := scale (area x x z).pos (unscale (mulPos g.pos f.pos) p)
  have h : (area x x z).v=0 := by dsimp only [area,delta];rw [diag,zeroTimes]
  unfold RelationalTail.Sep
  rw [h,zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,timesComm (area x y z).v,switch]
  exact t

theorem pull (hk : 0<k) (e : Same (area x y z) (add g (neg f)))
    (bnd : le (atom (-m)) z ∧ le z (atom m)) (n : Near (k*m) x y) : Near k f g := by
  exact ⟨fun s => (RateMotion.right hk bnd (expand e s)).elim n.1 n.2,
    fun s => (RateMotion.right hk bnd (expand (SignedQuotient.swap e) s)).elim n.2 n.1⟩
#print axioms pull

private theorem double (hk : 0<k) : 0<2*k := mulPos (positive 1) hk
private theorem symm {m : Int} (h : Close m X Y) : Close m Y X := by
  obtain ⟨n,h⟩ := h
  exact ⟨n,fun y x hy hx => ⟨(h x y hx hy).2,(h x y hx hy).1⟩⟩

/-- Only one valid slope witness is required after each cutoff. -/
theorem often (hk : 0<k) (e : PositiveComparison.Hits X F Y G (atom (-m)) (atom m))
    (n : Close (k*m) X Y) : ∀ i, ∃ f g, Late F i f ∧ Late G i g ∧ Near k f g := by
  obtain ⟨j,v⟩ := n
  intro i
  obtain ⟨x,f,y,g,h,hx,hf,hy,hg,_,r,p,q⟩ := e (i+j)
  exact ⟨_,_,lower_cutoff (Nat.le_add_right _ _) hf,lower_cutoff (Nat.le_add_right _ _) hg,
    pull hk r ⟨p,q⟩ (v x y (lower_cutoff (Nat.le_add_left _ _) hx)
      (lower_cutoff (Nat.le_add_left _ _) hy))⟩

/-- No decidability of center coincidence. A putative failure of the
    requested distance is already contradicted by cofinal witnesses. -/
theorem upgrade (hk : 0<k) (cf : Cauchy F) (cg : Cauchy G)
    (h : ¬¬(∀ i, ∃ f g, Late F i f ∧ Late G i g ∧ Near (2*(2*k)) f g)) : Close k F G := by
  obtain ⟨i,f⟩ := cf _ (double hk)
  obtain ⟨j,g⟩ := cg _ (double (double hk))
  refine ⟨i+j,?_⟩
  intro x y hx hy
  have u := lower_cutoff (Nat.le_add_right _ _) hx
  have v := lower_cutoff (Nat.le_add_left _ _) hy
  constructor
  · intro bad
    apply h
    intro e
    obtain ⟨w,z,a,b,t⟩ := e (i+j)
    have s := (RelationalTail.split bad w).resolve_left (f w x (lower_cutoff (Nat.le_add_right _ _) a) u)
    exact t.1 ((RelationalTail.split s z).resolve_right (g y z v (lower_cutoff (Nat.le_add_left _ _) b)))
  intro bad
  apply h
  intro e
  obtain ⟨w,z,a,b,t⟩ := e (i+j)
  have s := (RelationalTail.split bad w).resolve_right (f x w u (lower_cutoff (Nat.le_add_right _ _) a))
  exact t.2 ((RelationalTail.split s z).resolve_left (g z y (lower_cutoff (Nat.le_add_left _ _) b) v))

private theorem tight (g : Agree F G) (hk : 0<k) (s : Supply F) (t : Supply G) :
    ∀ i, ∃ f h, Late F i f ∧ Late G i h ∧ Near k f h := by
  obtain ⟨i,u⟩ := g.1 k hk
  obtain ⟨j,v⟩ := g.2 k hk
  intro n
  obtain ⟨x,hx⟩ := s (n+(i+j))
  obtain ⟨y,hy⟩ := t (n+(i+j))
  have a := Nat.le_trans (Nat.le_add_right i j) (Nat.le_add_left (i+j) n)
  have b := Nat.le_trans (Nat.le_add_left j i) (Nat.le_add_left (i+j) n)
  exact ⟨x,y,lower_cutoff (Nat.le_add_right _ _) hx,lower_cutoff (Nat.le_add_right _ _) hy,
    v _ _ (lower_cutoff b hy) (lower_cutoff b hx),u _ _ (lower_cutoff a hx) (lower_cutoff a hy)⟩

private theorem clip (hm : 0<m) (w : m≤k) (h : Close k X Y) : Close m X Y := by
  obtain ⟨n,t⟩ := h
  have grow {a b : Value} (e : Sep m a b) : Sep k a b :=
    tri e (rightScale ((gap _ _).mp (RelationalTail.pos hm e)) w)
  exact ⟨n,fun a b x y => ⟨fun e => (t a b x y).1 (grow e),fun e => (t a b x y).2 (grow e)⟩⟩

#print axioms often
#print axioms upgrade
private theorem atomBound (z : Value) :
    ∃ M, (0:Int)<M ∧ le (atom (-M)) z ∧ le z (atom M) := by
  have h : ∃ M, (0:Int)<M ∧ -M≤z.v ∧ z.v≤M := by
    by_cases n : 0<z.v
    · have e := negOrder (weak n)
      rw [Int.neg_zero] at e
      exact ⟨_,n,tri e (weak n),refl _⟩
    by_cases d : 0< -z.v
    · exact ⟨_,d,by rw [Int.neg_neg];exact refl _,tri (order n) (weak d)⟩
    have u := negOrder (order d)
    rw [Int.neg_zero,Int.neg_neg] at u
    exact ⟨1,positive 0,tri (show (-1:Int)≤0 by decide) u,tri (order n) (weak (positive 0))⟩
  obtain ⟨M,p,s,t⟩ := h
  have e := scale p (show 1≤z.d from z.pos)
  rw [timesComm _ 1,Int.one_mul] at e
  have r := negOrder e
  rw [timesComm M z.d,←timesNeg,timesComm] at r
  refine ⟨M,p,?_⟩
  dsimp only [le,atom]
  rw [timesComm z.v 1,Int.one_mul]
  exact ⟨tri r s,tri t e⟩


theorem limits (s : Supply Y) (c : Cauchy Y) :
    ∃ K : Int, 0<K ∧ Lower Y (atom (-K)) ∧ Upper Y (atom K) := by
  obtain ⟨⟨p,f⟩,⟨q,g⟩⟩ := CleanCut.inhabited s c
  obtain ⟨r,hr,a,_⟩ := atomBound p
  obtain ⟨t,ht,_,b⟩ := atomBound q
  have r1 : r≤r+t := by
    have z := orderJoin (refl r) (weak ht)
    rw [Int.add_zero] at z
    exact z
  have t1 : t≤r+t := by
    have z := orderJoin (refl t) (weak hr)
    rw [Int.add_zero,comm t] at z
    exact z
  have l : le (atom (-(r+t))) (atom (-r)) := rightScale (positive 0) (negOrder r1)
  have u : le (atom t) (atom (r+t)) := rightScale (positive 0) t1
  exact ⟨_,tri hr r1,CleanCut.lower_closed l (CleanCut.lower_closed a f),
    CleanCut.upper_closed u (CleanCut.upper_closed b g)⟩

private theorem fixed (x : Value) : Supply (constant x) :=
  fun n => ⟨x,n,Nat.le_refl _,rfl⟩

private theorem stable (x : Value) : Cauchy (constant x) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,a⟩ ⟨_,_,b⟩ h
  change y=x at a
  change z=x at b
  subst y z
  exact noLt (refl _) (RelationalTail.pos hk h)

variable {P : Value → Family}

def Continuous (P : Value → Family) (a b : Value) (X M : Family) :=
  ∀ k : Int, 0<k → ∃ n : Int, 0<n ∧
    ∀ x, le a x → le x b → Close n X (constant x) → Close k M (atPoint P x)

theorem primitive (sx : Supply X) (cx : Cauchy X) (sm : Supply M) (cm : Cauchy M)
    (sy : Supply Y) (cy : Cauchy Y) (s : EndpointTest.Supplied P a b)
    (c : ∀ x, le a x → le x b → Cauchy (atPoint P x))
    (consistent : ∀ x, le a x → le x b → Agree (constant x) X → Agree (atPoint P x) M)
    (d : MetricProbe.Limit P a b X M Y) : Continuous P a b X M := by
  obtain ⟨K,hK,lo,hi⟩ := limits sy cy
  obtain ⟨j,hj,f⟩ := MetricChart.slack sy lo hi
  obtain ⟨m,hm,L,U⟩ := d j hj
  intro k hk
  let q := 2*(2*k)
  have hq : 0<q := double (double hk)
  have hp := mulPos hq hK
  have r := orderJoin (refl m) (weak hp)
  rw [Int.add_zero] at r
  have t := orderJoin (refl (q*K)) (weak hm)
  rw [Int.add_zero,comm (q*K)] at t
  refine ⟨m+q*K,tri hm r,?_⟩
  intro x ax xb near
  have a' := clip hm r near
  have b' := clip hp t near
  have sp := s x ax xb
  apply upgrade hk cm (c x ax xb)
  intro bad
  have nl : ¬Lower X x := by
    intro h
    obtain ⟨v,w⟩ := f _ (L x ax h a')
    have hit := PrimitiveRate.hits (PrimitiveRate.supply (fixed x) sp sx sm (PrimitiveRate.left h)) v w
    apply bad
    intro n
    obtain ⟨p,q',i,o,u⟩ := often hq hit (symm b') n
    exact ⟨q',p,o,i,u.2,u.1⟩
  have nu : ¬Upper X x := by
    intro h
    obtain ⟨v,w⟩ := f _ (U x xb h a')
    have hit := PrimitiveRate.hits (PrimitiveRate.supply sx sm (fixed x) sp (PrimitiveRate.right h)) v w
    exact bad (often hq hit b')
  have eq : Agree (constant x) X := by
    constructor
    · apply PositiveComparison.closed (stable x) cx
      rintro ⟨i,o,n,g⟩
      exact nu ⟨i,o,n,fun y hy => g y x hy ⟨n,Nat.le_refl _,rfl⟩⟩
    apply PositiveComparison.closed cx (stable x)
    rintro ⟨i,o,n,g⟩
    exact nl ⟨i,o,n,fun y hy => g x y ⟨n,Nat.le_refl _,rfl⟩ hy⟩
  have e := consistent x ax xb eq
  exact bad (tight ⟨e.2,e.1⟩ hq sm sp)

#print axioms limits
#print axioms primitive

/-- Primitive continuity on rational approaches is an output, not an
    extra premise, under the represented derivative hypotheses. -/
theorem at_center {H : Value → Value → Prop} {L U : Value → Prop}
    (d : MetricProbe.Derivative P H a b) (s : EndpointTest.Supplied P a b)
    (core : Core L U) (lo : ∀ x, lt x a → L x) (hi : ∀ x, lt b x → U x) :
    ∃ X M Y, Supply X ∧ Cauchy X ∧ (∀ r, (Lower X r ↔ L r) ∧ (Upper X r ↔ U r)) ∧
      Supply M ∧ Cauchy M ∧ Supply Y ∧ Cauchy Y ∧
      (∀ x, le a x → le x b → Agree (constant x) X → Agree (atPoint P x) M) ∧
      MetricProbe.Limit P a b X M Y ∧ Continuous P a b X M := by
  obtain ⟨X,M,Y,sx,cx,e,sm,cm,sy,cy,_,eq,f⟩ := d L U core lo hi
  have p := PrimitiveRate.derivative (MetricProbe.derivative d) s
  exact ⟨X,M,Y,sx,cx,e,sm,cm,sy,cy,eq,f,
    primitive sx cx sm cm sy cy s (fun _ => PositiveOrdinary.primitive p) eq f⟩

#print axioms at_center
end RateContinuity
