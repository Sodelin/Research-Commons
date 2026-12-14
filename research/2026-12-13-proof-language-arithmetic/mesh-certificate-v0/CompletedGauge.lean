import SignedQuotient
import GaugeBar
set_option autoImplicit false
namespace CompletedGauge
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Lower Upper Late Below Sep mid)
open SignedOrderCore PairArithmetic
open NamedGraph (constant Agree)
open WindowSlope (le)
open CutAudit (lt Core)
open ReverseLocal (atPoint)
open CenterTilt (Bracket supplied middle edge)
open AnchoredMean (Up tilted)
open GaugeBar (Branch Left Right Bar)
variable {a b x y z : Value} {X M Y : Family} {P : Value → Family}
variable {D : (Value → Prop) → (Value → Prop) → Family → Prop} {j k : Int}

-- D assigns ordinate names to completed centers. No continuity,
-- uniform modulus or global selector for those names is required.
def Derivative (P : Value → Family)
    (D : (Value → Prop) → (Value → Prop) → Family → Prop) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ X M Y, Supply X ∧ Cauchy X ∧ (∀ r, (Lower X r ↔ L r) ∧ (Upper X r ↔ U r)) ∧
      Supply M ∧ Cauchy M ∧ Supply Y ∧ Cauchy Y ∧ D L U Y ∧
      (∀ x, le a x → le x b → Agree (constant x) X → Agree (atPoint P x) M) ∧
      SignedQuotient.Limit P a b X M Y

private theorem fixed (x : Value) : Supply (constant x) ∧ Cauchy (constant x) := by
  refine ⟨fun n => ⟨x,n,Nat.le_refl _,rfl⟩,?_⟩
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,e⟩ ⟨_,_,d⟩ h
  change y=x at e
  change z=x at d
  subst y z
  exact noLt (refl _) (RelationalTail.pos hk h)


theorem coherent (h : Derivative P D a b) (ax : le a x) (xb : le x b) :
    Cauchy (atPoint P x) := by
  obtain ⟨L,U,q,lo,hi⟩ := PointCoherence.rational x
  have left (t : Value) (e : lt t a) : L t := by
    apply (lo t).mpr
    have z := ltScale x.pos e
    have w := scale t.pos ax
    apply ltUnscale a.pos
    simp only [slide,timesComm,switch] at z w ⊢
    exact tri z w
  have right (t : Value) (e : lt b t) : U t := by
    apply (hi t).mpr
    have z := ltScale x.pos e
    have w := scale t.pos xb
    apply ltUnscale b.pos
    simp only [slide,timesComm,switch] at z w ⊢
    exact weakStrict w z
  obtain ⟨X,M,Y,sx,cx,e,sm,_,_,_,_,eq,_⟩ := h L U q left right
  obtain ⟨s,c⟩ := fixed x
  have f := RationalAnchor.strict (F:=constant x) (q:=x)
    (fun n => ⟨x,⟨n,Nat.le_refl _,rfl⟩,rfl⟩) c
  have same : Agree (constant x) X := (RelationalTail.same_iff s sx c cx).mpr
    (fun r => (f r).1.trans ((lo r).symm.trans (e r).1.symm))
  have g := eq x ax xb same

  exact WeakAnchored.through sm g.1 g.2

private theorem bottom (h : Up (constant x) X) : Lower X x := by
  obtain ⟨k,hk,n,t⟩ := h
  exact ⟨k,hk,n,fun y g => t x y ⟨n,Nat.le_refl _,rfl⟩ g⟩

private theorem top (h : Up X (constant x)) : Upper X x := by
  obtain ⟨k,hk,n,t⟩ := h
  exact ⟨k,hk,n,fun y g => t y x g ⟨n,Nat.le_refl _,rfl⟩⟩


-- One chart controls only those rational intervals containing the
-- chosen completed tag. Lower/upper inequalities are for tilted P.
def Chart (P : Value → Family)
    (D : (Value → Prop) → (Value → Prop) → Family → Prop)
    (a b : Value) (j : Int) (L U : Value → Prop) (p q l u : Value) :=
  L p ∧ U q ∧ ¬Sep j l u ∧
    (∃ Y, D L U Y ∧ Supply Y ∧ Cauchy Y ∧ Lower Y l ∧ Upper Y u) ∧
    ∀ x y, le a x → le y b → lt p x → lt y q → ¬U x → ¬L y →
      Below (tilted P l x) (tilted P l y) ∧
      Below (OrientedCut.reverse (tilted P u x)) (OrientedCut.reverse (tilted P u y))

theorem chart (h : Derivative P D a b) (s : EndpointTest.Supplied P a b) (hj : 0<j) :
    ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
      ∃ p q l u, Chart P D a b j L U p q l u := by
  intro L U core lo hi
  obtain ⟨X,M,Y,sx,cx,e,sm,cm,sy,cy,assigned,eq,d⟩ := h L U core lo hi
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := CleanCut.inhabited sy cy
  have limit := (SignedQuotient.criterion sx cx (fun z p => (e z).1.mpr (lo z p))
    (fun z p => (e z).2.mpr (hi z p))).mp d
  have probe := (MetricProbe.criterion sx cx sy cy).mp limit
  have brackets (l u : Value) (vl : Lower Y l) (wu : Upper Y u) :
      ∃ p q, L p ∧ U q ∧
        (∀ x, le a x → lt p x → ¬U x →
          Bracket False (constant x) (atPoint P x) X M l u) ∧
        (∀ y, le y b → lt y q → ¬L y →
          Bracket False X M (constant y) (atPoint P y) l u) := by
    obtain ⟨p,q,lp,uq,A,B⟩ := probe l u vl wu
    refine ⟨p,q,(e p).1.mp lp,(e q).2.mp uq,?_,?_⟩
    · intro x ax px nx
      have xb : le x b := order (fun bad => nx (hi _ bad))
      obtain ⟨sr,cr⟩ := fixed x
      have sf := s x ax xb
      exact PositiveComparison.compare sr sx sf sm cr cx (coherent h ax xb) cm
        (PositiveComparison.closed cr cx (fun z => nx ((e x).2.mp (top z)))) (eq x ax xb)
        (fun z => PrimitiveRate.hits (PrimitiveRate.supply sr sf sx sm z)
          (A x ax px (bottom z)).1 (A x ax px (bottom z)).2)
    intro y yb yq ny
    have ay : le a y := order (fun bad => ny (lo _ bad))
    obtain ⟨sr,cr⟩ := fixed y
    have sf := s y ay yb
    have symm {R T : Family} (r : Agree R T) : Agree T R := ⟨r.2,r.1⟩
    exact PositiveComparison.compare sx sr sm sf cx cr cm (coherent h ay yb)
      (PositiveComparison.closed cx cr (fun z => ny ((e y).1.mp (bottom z))))
      (fun r => symm (eq y ay yb (symm r)))
      (fun z => PrimitiveRate.hits (PrimitiveRate.supply sx sm sr sf z)
        (B y yb yq (top z)).1 (B y yb yq (top z)).2)

  obtain ⟨l,u,vl,wu,gap'⟩ := CutMesh.narrow (MetricChart.core sy cy) hv hw hj
  obtain ⟨p,q,lp,uq,A,B⟩ := brackets l u vl wu
  refine ⟨p,q,l,u,lp,uq,gap',⟨Y,assigned,sy,cy,vl,wu⟩,?_⟩
  intro x y ax yb px yq nx ny
  have r := A x ax px nx
  have t := B y yb yq ny
  exact ⟨WeakAnchored.through (supplied sx sm l)
    (CenterTilt.lower r (edge P x l) (middle X M l)).1
    (CenterTilt.lower t (middle X M l) (edge P y l)).1,
    WeakAnchored.through (OrientedCut.supply (supplied sx sm u))
    (CenterTilt.upper r (edge P x u) (middle X M u)).1
    (CenterTilt.upper t (middle X M u) (edge P y u)).1⟩

#print axioms coherent
#print axioms chart

private theorem tr (p : le x y) (q : le y z) : le x z := by
  have f := scale z.pos p
  have g := scale x.pos q
  apply unscale y.pos
  simp only [slide,timesComm,switch] at f g ⊢
  exact tri f g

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

private theorem halves (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩


variable {l r : Nat → Value}

private theorem bounds (h : Branch a b l r) (ab : le a b) (i : Nat) :
    le (l i) (r i) := by
  induction i with
  | zero => rw [h.1,h.2.1];exact ab
  | succ i ih =>
    rcases h.2.2 i with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
    · exact (halves ih).1
    exact (halves ih).2

private theorem nested (h : Branch a b l r) (ab : le a b) {i j : Nat} (ij : i≤j) :
    le (l i) (l j) ∧ le (r j) (r i) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero ij];exact ⟨refl _,refl _⟩
  | succ j ih =>
    cases Nat.eq_or_lt_of_le ij with
    | inl e => rw [e];exact ⟨refl _,refl _⟩
    | inr t =>
      obtain ⟨u,v⟩ := ih (Nat.le_of_lt_succ t)
      obtain ⟨g,f⟩ := halves (bounds h ab j)
      rcases h.2.2 j with ⟨p,q⟩|⟨p,q⟩ <;> rw [p,q]
      · exact ⟨u,tr f v⟩
      exact ⟨tr u g,v⟩



-- A finite binary subdivision with any admissible leaf test.
inductive Division (C : Value → Value → Prop) : Value → Value → Prop where
  | leaf {x y} : C x y → Division C x y
  | split {x y} : Division C x (mid x y) → Division C (mid x y) y → Division C x y

-- Each branch determines a completed tag lying in EVERY closed
-- interval on the branch, not necessarily equal to a rational code.
theorem cousin {C : Value → Value → Prop} (ab : le a b) (hk : 0<k) (bar : Bar a b)
    (loc : ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
      ∃ p q, L p ∧ U q ∧ ∀ x y, le a x → le x y → le y b →
        lt p x → lt y q → ¬U x → ¬L y → ¬Sep k x y → C x y) :
    Division C a b := by
  apply bar _ (fun _ _ => Division.split)
  intro l r h
  obtain ⟨p,q,⟨i,f⟩,⟨m,g⟩,test⟩ := loc _ _ (GaugeBar.cut h ab)
    (fun _ e => ⟨0,by rw [h.1];exact e⟩) (fun _ e => ⟨0,by rw [h.2.1];exact e⟩)
  obtain ⟨n,small⟩ := GaugeBar.narrow h k
  let z := i+m+n
  have iz : i≤z := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have mz : m≤z := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have nz : n≤z := Nat.le_add_left _ _
  obtain ⟨u,v⟩ := nested h ab (Nat.zero_le z)
  rw [h.1] at u
  rw [h.2.1] at v
  refine ⟨z,.leaf (test _ _ u (bounds h ab z) v (tt f (nested h ab iz).1)
    (tl (nested h ab mz).2 g) ?_ ?_ ?_)⟩
  · rintro ⟨w,bad⟩
    exact noLt (tr (nested h ab (Nat.le_add_right z w)).1
      (tr (bounds h ab _) (nested h ab (Nat.le_add_left w z)).2)) bad
  · rintro ⟨w,bad⟩
    exact noLt (tr (nested h ab (Nat.le_add_left w z)).1
      (tr (bounds h ab _) (nested h ab (Nat.le_add_right z w)).2)) bad
  intro big
  exact small (CutMesh.left hk (nested h ab nz).1 (CutMesh.right hk (nested h ab nz).2 big))

def Fine (P : Value → Family)
    (D : (Value → Prop) → (Value → Prop) → Family → Prop)
    (a b : Value) (j k : Int) (x y : Value) :=
  le a x ∧ le x y ∧ le y b ∧ ¬Sep k x y ∧
  ∃ L U p q l u, Core L U ∧ (∀ t, lt t a → L t) ∧ (∀ t, lt b t → U t) ∧
    Chart P D a b j L U p q l u ∧
    lt p x ∧ lt y q ∧ ¬U x ∧ ¬L y

theorem partition (ab : le a b) (bar : Bar a b) (h : Derivative P D a b)
    (s : EndpointTest.Supplied P a b) (hj : 0<j) (hk : 0<k) :
    Division (Fine P D a b j k) a b := by
  apply cousin ab hk bar
  intro L U c f g
  obtain ⟨p,q,l,u,test⟩ := chart h s hj L U c f g
  exact ⟨p,q,test.1,test.2.1,fun _ _ ax xy yb px yq nx ny narrow =>
    ⟨ax,xy,yb,narrow,L,U,p,q,l,u,c,f,g,test,px,yq,nx,ny⟩⟩

#print axioms cousin
#print axioms partition
end CompletedGauge
