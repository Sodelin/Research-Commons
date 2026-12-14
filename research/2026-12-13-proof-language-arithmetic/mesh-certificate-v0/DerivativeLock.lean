import GaugeComparison
import RateGate
set_option autoImplicit false
namespace DerivativeLock
open ModulusZone (Value)
open RelationalTail (Family Supply Late Cauchy Below Sep Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open NamedGraph (constant Agree)
open NamedContinuity (Center close_of_agree join clip reverse)
open RateGate (Ready)
open SignedQuotient (Limit Apart rate)
open ReverseLocal (atPoint)
open MetricChart (Close)
variable {X Y A B F G M N : Family} {a b : Value} {k m : Int}
variable {P Q : Value → Family} {D E : (Value → Prop) → (Value → Prop) → Family → Prop}
variable {L U : Value → Prop}

private theorem fixed (x : Value) : Ready (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,?_⟩
  intro k hk
  refine ⟨0,?_⟩
  rintro y w ⟨_,_,a⟩ ⟨_,_,b⟩ h
  change y=x at a
  change w=x at b
  subst y w
  exact noLt (refl _) (RelationalTail.pos hk h)

-- A nearby but positively apart rational exists also at either endpoint.
theorem puncture (ab : lt a b) (x : Center a b X) (hk : 0<k) :
    ∃ t, le a t ∧ le t b ∧ Apart X (constant t) ∧ Close k X (constant t) := by
  obtain ⟨s,c,lo,hi⟩ := x
  obtain ⟨p,q,l,u,v⟩ := MetricChart.chart s c hk
  have pb : le p b := order (fun r => RelationalTail.disjoint s l (hi p r))
  have aq : le a q := order (fun r => RelationalTail.disjoint s (lo q r) u)
  have pq := weak (CleanCut.separated s l u)
  by_cases t : p.v*a.d<a.v*p.d
  · by_cases w : b.v*q.d<q.v*b.d
    · rcases RelationalTail.located (p:=a) (q:=b) s c ab with i|o
      · exact ⟨a,refl _,weak ab,(SignedQuotient.direction s c).mpr (.inl i),v a (weak t) aq⟩
      exact ⟨b,weak ab,refl _,(SignedQuotient.direction s c).mpr (.inr o),v b pb (weak w)⟩
    exact ⟨q,aq,order w,(SignedQuotient.direction s c).mpr (.inr u),v q pq (refl _)⟩
  exact ⟨p,order t,pb,(SignedQuotient.direction s c).mpr (.inl l),v p (refl _) pq⟩

theorem common (ab : lt a b) (x : Center a b X) (y : Center a b Y)
    (e : Agree X Y) (hk : 0<k) (hm : 0<m) :
    ∃ t, le a t ∧ le t b ∧ Apart X (constant t) ∧ Apart Y (constant t) ∧
      Close k X (constant t) ∧ Close m Y (constant t) := by
  have w := mulPos (positive 1) hm
  have i := orderJoin (refl k) (weak w)
  have j := orderJoin (weak hk) (refl (2*m))
  rw [Int.add_zero] at i
  rw [comm 0,Int.add_zero] at j
  obtain ⟨t,l,r,p,c⟩ := puncture ab x (tri hk i)
  have v := (fixed t).2
  exact ⟨t,l,r,p,RateGate.recode y.1 (fixed t).1 e ⟨v,v⟩ p,clip hk i c,
    join x.1 (reverse (close_of_agree e w)) (clip w j c)⟩

-- Two differently coded slope limits using the same primitive
-- are tested at one common positive-apartness rational.
theorem slopes (ab : lt a b) (x : Center a b X) (y : Center a b Y)
    (f : Ready F) (g : Ready G) (e : Agree X Y) (r : Agree F G)
    (s : ∀ t, le a t → le t b → Ready (atPoint P t))
    (d : Limit P a b X F M) (u : Limit P a b Y G N) : Agree M N := by
  have close (k : Int) (hk : 0<k) : Close k M N := by
    have p := mulPos (positive 1) hk
    have q := mulPos (positive 1) p
    obtain ⟨i,h,left⟩ := d _ p
    obtain ⟨j,w,right⟩ := u _ q
    obtain ⟨t,at',tb,l,o,v,z⟩ := common ab x y e h w
    have a' : Ready X := ⟨x.1,x.2.1⟩
    have b' : Ready Y := ⟨y.1,y.2.1⟩
    have t' := fixed t
    have c := s t at' tb
    have m' := RateGate.preserve a' f t' c e (show Agree (constant t) (constant t) from ⟨t'.2,t'.2⟩)
      r (show Agree (atPoint P t) (atPoint P t) from ⟨c.2,c.2⟩) l
    exact join (RateGate.quotient a' f t' c l).1 (left t at' tb l v)
      (join (RateGate.quotient b' g t' c o).1 (close_of_agree m' q) (reverse (right t at' tb o z)))
  constructor <;> intro k hk <;> obtain ⟨n,w⟩ := close k hk
  · exact ⟨n,fun _ _ h g => (w _ _ h g).2⟩
  exact ⟨n,fun _ _ h g => (w _ _ g h).1⟩

#print axioms puncture
#print axioms common
#print axioms slopes

-- Membership of an arbitrary D is deliberately NOT used here.
def Correct (P : Value → Family) (a b : Value)
    (L U : Value → Prop) (M : Family) :=
  ∃ X F, Supply X ∧ Cauchy X ∧ (∀ t, (Lower X t ↔ L t) ∧ (Upper X t ↔ U t)) ∧
    Supply F ∧ Cauchy F ∧ Supply M ∧ Cauchy M ∧
    (∀ t, le a t → le t b → Agree (constant t) X → Agree (atPoint P t) F) ∧
    Limit P a b X F M

theorem unique (ab : lt a b) (s : EndpointTest.Supplied P a b)
    (c : ∀ t, le a t → le t b → Cauchy (atPoint P t))
    (lo : ∀ t, lt t a → L t) (hi : ∀ t, lt b t → U t)
    (d : Correct P a b L U M) (u : Correct P a b L U N) : Agree M N := by
  obtain ⟨X,F,sx,cx,v,sf,cf,sm,cm,f,i⟩ := d
  obtain ⟨Y,G,sy,cy,w,sg,cg,sn,cn,g,j⟩ := u
  have x : Center a b X := ⟨sx,cx,fun t h => (v t).1.mpr (lo _ h),fun t h => (v t).2.mpr (hi _ h)⟩
  have y : Center a b Y := ⟨sy,cy,fun t h => (w t).1.mpr (lo _ h),fun t h => (w t).2.mpr (hi _ h)⟩
  have e := (RelationalTail.same_iff sx sy cx cy).mpr (fun t => (v t).1.trans (w t).1.symm)
  have r := RateContinuity.primitive sx cx sf cf sm cm s c f
    ((SignedQuotient.criterion sx cx x.2.2.1 x.2.2.2).mp i)
  have t := RateContinuity.primitive sy cy sg cg sn cn s c g
    ((SignedQuotient.criterion sy cy y.2.2.1 y.2.2.2).mp j)
  exact slopes ab x y ⟨sf,cf⟩ ⟨sg,cg⟩ e (NamedContinuity.unique (weak ab) s r y t e)
    (fun t l h => ⟨s t l h,c t l h⟩) i j

theorem ordered (ab : lt a b) (s : EndpointTest.Supplied P a b)
    (h : CompletedGauge.Derivative P D a b) :
    GaugeComparison.Ordered (Correct P a b) (Correct P a b) a b :=
  fun _ _ _ lo hi _ _ d u _ _ _ _ =>
    (unique ab s (fun _ => CompletedGauge.coherent h) lo hi d u).1

#print axioms unique
#print axioms ordered

def SomePair (P Q : Value → Family) (a b : Value) :=
  ∀ L U, Core L U → (∀ t, lt t a → L t) → (∀ t, lt b t → U t) →
    ∃ M N, Correct P a b L U M ∧ Correct Q a b L U N ∧ Below M N

theorem complete (ready : ∀ L U, Core L U → (∀ t, lt t a → L t) → (∀ t, lt b t → U t) →
    ∃ M, Correct P a b L U M) : CompletedGauge.Derivative P (Correct P a b) a b := by
  intro L U c lo hi
  obtain ⟨M,d⟩ := ready L U c lo hi
  have i := d
  obtain ⟨X,F,sx,cx,v,sf,cf,sm,cm,f,l⟩ := i
  exact ⟨X,F,M,sx,cx,v,sf,cf,sm,cm,d,f,l⟩

theorem witness_order (ab : lt a b) (s : EndpointTest.Supplied P a b)
    (t : EndpointTest.Supplied Q a b) (h : SomePair P Q a b) :
    CompletedGauge.Derivative P (Correct P a b) a b ∧
    CompletedGauge.Derivative Q (Correct Q a b) a b ∧
    GaugeComparison.Ordered (Correct P a b) (Correct Q a b) a b := by
  have dp : CompletedGauge.Derivative P (Correct P a b) a b := by
    apply complete
    intro L U c lo hi
    obtain ⟨M,_,d,_⟩ := h L U c lo hi
    exact ⟨M,d⟩
  have dq : CompletedGauge.Derivative Q (Correct Q a b) a b := by
    apply complete
    intro L U c lo hi
    obtain ⟨_,N,_,u,_⟩ := h L U c lo hi
    exact ⟨N,u⟩
  refine ⟨dp,dq,?_⟩
  intro L U c lo hi M N d u _ _ _ _
  obtain ⟨X,Y,f,g,p⟩ := h L U c lo hi
  have v := unique ab s (fun _ => CompletedGauge.coherent dp) lo hi d f
  have w := unique ab t (fun _ => CompletedGauge.coherent dq) lo hi g u
  obtain ⟨_,_,_,_,_,_,_,sx,_⟩ := f
  obtain ⟨_,_,_,_,_,_,_,sy,_⟩ := g
  exact WeakAnchored.through sx v.1 (WeakAnchored.through sy p w.1)

theorem compare (ab : lt a b) (bar : GaugeBar.Bar a b) (s : EndpointTest.Supplied P a b)
    (t : EndpointTest.Supplied Q a b) (h : SomePair P Q a b) :
    Below (GaugeWindow.increment P a b) (GaugeWindow.increment Q a b) := by
  obtain ⟨dp,dq,o⟩ := witness_order ab s t h
  exact GaugeComparison.compare (weak ab) bar dp dq s t o

#print axioms complete
#print axioms witness_order
#print axioms compare
end DerivativeLock
