import NamedContinuity
import SignedCut
set_option autoImplicit false
namespace NamedSecant
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper Late lower_cutoff Sep)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt)
open NamedGraph (constant Agree)
open ReverseLocal (atPoint)
open MetricChart (Close)
open NamedContinuity (Center ValueAt)
open SignedQuotient (rate Apart)
open MovingWindow (Near)
variable {X F Y G Z U V : Family} {P : Value → Family} {a b x : Value} {k m : Int} {n : Nat}

private theorem double (hk : 0<k) : 0<2*k := mulPos (positive 1) hk

/-- A shrinking rational envelope absorbs pointwise approximations even
    when they are absent from the initial name. -/
def envelope (X : Family) : Family := fun n x =>
  ∃ y, Late X n y ∧ Near (Int.ofNat n+1) y x

theorem includeLate (s : Late X n x) : Late (envelope X) n x := by
  have h : ¬Sep (Int.ofNat n+1) x x :=
    fun e => noLt (refl _) (RelationalTail.pos (positive n) e)
  exact ⟨n,Nat.le_refl _,x,s,h,h⟩

theorem includeSupply (s : Supply X) : Supply (envelope X) := by
  intro n
  obtain ⟨x,t⟩ := s n
  exact ⟨x,includeLate t⟩

private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _

theorem closeness (c : Cauchy X) (hk : 0<k) : Close k X (envelope X) := by
  obtain ⟨j,h⟩ := c _ (double hk)
  obtain ⟨r,e⟩ := oneRep (double hk)
  refine ⟨r+j,?_⟩
  rintro x y f ⟨i,t,z,g,p,q⟩
  have m : 2*k≤Int.ofNat i+1 := by
    rw [e]; exact castLe (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right _ _) t))
  have grow {u v : Value} (a' : Sep (2*k) u v) : Sep (Int.ofNat i+1) u v :=
    tri a' (rightScale ((gap _ _).mp (RelationalTail.pos (double hk) a')) m)
  have u := lower_cutoff (Nat.le_add_left _ _) f
  have v := lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) t) g
  exact ⟨fun bad => p (grow ((RelationalTail.split bad z).resolve_left (h _ _ v u))),
    fun bad => q (grow ((RelationalTail.split bad z).resolve_right (h _ _ u v)))⟩

theorem stable (s : Supply X) (c : Cauchy X) : Cauchy (envelope X) := by
  intro k hk
  have u := closeness c (double hk)
  obtain ⟨n,t⟩ := NamedContinuity.join s (NamedContinuity.reverse u) u
  exact ⟨n,fun _ _ p q => (t _ _ p q).2⟩

private theorem carry (e : ∃ i, ∀ j, i≤j → ∀ z, (Late U j z ↔ Late V j z))
    (s : Supply V) (c : Cauchy V) : Supply U ∧ Cauchy U := by
  obtain ⟨i,e⟩ := e
  constructor
  · intro n
    obtain ⟨x,r⟩ := s (i+n)
    exact ⟨x,lower_cutoff (Nat.le_add_left _ _) ((e _ (Nat.le_add_right _ _) x).mpr r)⟩
  intro k hk
  obtain ⟨n,t⟩ := c k hk
  exact ⟨i+n,fun _ _ p q =>
    t _ _ (lower_cutoff (Nat.le_add_left _ _) ((e _ (Nat.le_add_right _ _) _).mp p))
      (lower_cutoff (Nat.le_add_left _ _) ((e _ (Nat.le_add_right _ _) _).mp q))⟩

theorem quotient (sx : Supply X) (cx : Cauchy X) (sf : Supply F) (cf : Cauchy F)
    (sy : Supply Y) (cy : Cauchy Y) (sg : Supply G) (cg : Cauchy G) (p : Apart X Y) :
    Supply (rate X F Y G) ∧ Cauchy (rate X F Y G) := by
  rcases SignedCut.side sx cx sy cy p with h|h
  · exact carry (SignedQuotient.positive h F G) (PrimitiveRate.supply sx sf sy sg h)
      (PrimitiveCut.cauchy sf sg cx cy cf cg h)
  obtain ⟨i,t⟩ := SignedQuotient.positive h G F
  apply carry _ (PrimitiveRate.supply sy sg sx sf h) (PrimitiveCut.cauchy sg sf cy cx cg cf h)
  exact ⟨i,fun j ij z => SignedQuotient.late.trans
    (Iff.trans ⟨SignedQuotient.reverse,SignedQuotient.reverse⟩
      (SignedQuotient.late.symm.trans (t j ij z)))⟩

#print axioms includeLate
#print axioms includeSupply
#print axioms closeness
#print axioms stable
#print axioms quotient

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

private theorem fixed (x : Value) : Supply (constant x) :=
  fun i => ⟨x,i,Nat.le_refl _,rfl⟩

private theorem fixedC (x : Value) : Cauchy (constant x) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro p q ⟨_,_,h⟩ ⟨_,_,g⟩ e
  change p=x at h
  change q=x at g
  subst p q
  exact noLt (refl _) (RelationalTail.pos hk e)

/-- The cutoff for each auxiliary rational quotient is chosen only
    after choosing the approximating rational, never uniformly over it. -/
theorem cofinal (ab : le a b) (s : EndpointTest.Supplied P a b)
    (c : ∀ x, le a x → le x b → Cauchy (atPoint P x))
    (sx : Supply X) (cx : Cauchy X) (sf : Supply F) (cf : Cauchy F) (sz : Supply Z)
    (hm : 0<m)
    (t : ∀ x, le a x → le x b → Apart X (constant x) → Close m X (constant x) →
      Close k Z (rate X F (constant x) (atPoint P x)))
    (y : Center a b Y) (g : ValueAt P a b Y G) (p : Apart X Y) (u : Close (2*m) X Y)
    (i : Nat) : ∃ z w, Late Z i z ∧ Late (rate X F (envelope Y) (envelope G)) i w ∧
       Near k z w := by
  obtain ⟨r,hr,bad⟩ := p
  obtain ⟨d,hd,f⟩ := g.2.2 _ (positive i)
  obtain ⟨j,hj,both⟩ := joint (double hm) (double hr)
  obtain ⟨h,hh,more⟩ := joint hd (positive i)
  obtain ⟨x,l,b,h1,h2⟩ := NamedContinuity.both ab y hj hh
  obtain ⟨n,e⟩ := both _ _ h1
  obtain ⟨d',tight⟩ := more _ _ h2
  have apart : Apart X (constant x) :=
    ⟨_,double hr,fun q => bad (NamedContinuity.join (fixed x) q (NamedContinuity.reverse e))⟩
  obtain ⟨a',v⟩ := t x l b apart (NamedContinuity.join y.1 u n)
  obtain ⟨b',w⟩ := embed y.1 tight
  obtain ⟨c',r'⟩ := embed g.1 (f x l b d')
  let N := (i+a')+(b'+c')
  have i1 : i≤N := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have i2 : a'≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have i3 : b'≤N := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have i4 : c'≤N := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)
  obtain ⟨z,hz⟩ := sz N
  obtain ⟨q,hq⟩ := (quotient sx cx sf cf (fixed x) (fixedC x) (s x l b) (c x l b) apart).1 N
  refine ⟨z,q,lower_cutoff i1 hz,?_,v z q (lower_cutoff i2 hz) (lower_cutoff i2 hq)⟩
  obtain ⟨_,_,_,_,x1,x2,x3,x4,ne,eq⟩ := SignedQuotient.late.mp hq
  exact SignedQuotient.late.mpr ⟨_,_,_,_,lower_cutoff i1 x1,lower_cutoff i1 x2,
    w _ (lower_cutoff i3 x3),r' _ (lower_cutoff i4 x4),ne,eq⟩

def Limit (P : Value → Family) (a b : Value) (X F Z : Family) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ Y G, Center a b Y → ValueAt P a b Y G →
    Apart X Y → Close m X Y → Close k Z (rate X F Y G)

theorem extend (ab : le a b) (s : EndpointTest.Supplied P a b)
    (c : ∀ x, le a x → le x b → Cauchy (atPoint P x))
    (sx : Supply X) (cx : Cauchy X) (sf : Supply F) (cf : Cauchy F)
    (sz : Supply Z) (cz : Cauchy Z)
    (l : SignedQuotient.Limit P a b X F Z) : Limit P a b X F Z := by
  intro k hk
  obtain ⟨m,hm,f⟩ := l _ (double (double hk))
  refine ⟨_,double hm,?_⟩
  intro Y G y g p u
  have x : Apart X (envelope Y) := by
    obtain ⟨i,hi,bad⟩ := p
    refine ⟨i,hi,?_⟩
    rintro ⟨n,q⟩
    exact bad ⟨n,fun _ _ r t => q _ _ r (includeLate t)⟩
  have w := (quotient sx cx sf cf (includeSupply y.1) (stable y.1 y.2.1)
    (includeSupply g.1) (stable g.1 g.2.1) x).2
  obtain ⟨n,q⟩ := RateContinuity.upgrade hk cz w
    (fun bad => bad (cofinal ab s c sx cx sf cf sz hm f y g p u))
  refine ⟨n,?_⟩
  intro z r hz hr
  obtain ⟨_,_,_,_,x1,x2,x3,x4,ne,eq⟩ := SignedQuotient.late.mp hr
  exact q z r hz (SignedQuotient.late.mpr ⟨_,_,_,_,x1,x2,includeLate x3,includeLate x4,ne,eq⟩)

#print axioms cofinal
#print axioms extend

/-- At each completed center, the derivative against rational arguments
    holds also for every represented approach with positive apartness.
    Both signs use genuine signed differences; no interval sorting. -/
theorem derivative {H : Value → Value → Prop} {L U : Value → Prop}
    (ab : le a b) (d : MetricProbe.Derivative P H a b) (s : EndpointTest.Supplied P a b)
    (core : CutAudit.Core L U) (lo : ∀ x, lt x a → L x) (hi : ∀ x, lt b x → U x) :
    ∃ X F Z, Center a b X ∧ (∀ r, (Lower X r ↔ L r) ∧ (Upper X r ↔ U r)) ∧
      ValueAt P a b X F ∧ Supply Z ∧ Cauchy Z ∧
      MetricChart.Continuous H a b X Z ∧ Limit P a b X F Z := by
  obtain ⟨X,F,Z,sx,cx,e,sf,cf,sz,cz,z,cons,r⟩ := d L U core lo hi
  have a' := fun x h => (e x).1.mpr (lo x h)
  have b' := fun x h => (e x).2.mpr (hi x h)
  have p := PrimitiveRate.derivative (MetricProbe.derivative d) s
  have c : ∀ x, le a x → le x b → Cauchy (atPoint P x) :=
    fun _ => PositiveOrdinary.primitive p
  exact ⟨X,F,Z,⟨sx,cx,a',b'⟩,e,
    ⟨sf,cf,RateContinuity.primitive sx cx sf cf sz cz s c cons r⟩,
    sz,cz,z,extend ab s c sx cx sf cf sz cz ((SignedQuotient.criterion sx cx a' b').mpr r)⟩
#print axioms derivative
end NamedSecant
