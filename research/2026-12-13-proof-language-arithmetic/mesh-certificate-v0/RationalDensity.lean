import IntrinsicContinuity
set_option autoImplicit false
namespace RationalDensity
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



open RelationalTail (Late mid)
open NamedGraph (Agree constant)
abbrev Graph := Value → Value → Prop
variable {G : Graph} {m n : Value}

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


private theorem castLe {i j : Nat} (h : i≤j) : Int.ofNat i≤Int.ofNat j := by
  have p : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  change Int.NonNeg (Int.ofNat j-Int.ofNat i)
  rw [←p,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
  exact Int.NonNeg.mk _



-- Rational-only data. Dense does not require a sample at each point.
def Dense (G : Graph) (a b : Value) :=
  ∀ t p q, le a t → le t b → lt p t → lt t q →
    ∃ x y, le a x ∧ le x b ∧ lt p x ∧ lt x q ∧ G x y

def InDomain (a b : Value) (L U : Value → Prop) :=
  Core L U ∧ (∀ t, lt t a → L t) ∧ (∀ t, lt b t → U t)

def Band (G : Graph) (a b : Value) (L U : Value → Prop) (l u : Value) :=
  ∃ p q, L p ∧ U q ∧
    ∀ x y, le a x → le x b → lt p x → lt x q → G x y → le l y ∧ le y u

-- No putative output at a completed argument. Only the graph's
-- rational values in one neighborhood must admit each accuracy.
def Thin (G : Graph) (a b : Value) :=
  ∀ L U, InDomain a b L U → ∀ k : Int, 0<k →
    ∃ l u, Band G a b L U l u ∧ ¬Sep k l u

def values (G : Graph) (a b : Value) (L U : Value → Prop) : Family :=
  fun i v => ∃ l u, Band G a b L U l u ∧ ¬Sep (Int.ofNat i+1) l u ∧ v=mid l u

def assignment (G : Graph) (a b : Value) : Assignment :=
  fun L U Y => ∀ t,
    (Lower Y t ↔ ∃ l u, Band G a b L U l u ∧ lt t l) ∧
    (Upper Y t ↔ ∃ l u, Band G a b L U l u ∧ lt u t)

theorem overlap (ab : le a b) (d : Dense G a b) (c : InDomain a b L U)
    (f : Band G a b L U l u) (h : Band G a b L U m n) : le l n := by
  obtain ⟨p,q,lp,uq,i⟩ := f
  obtain ⟨r,s,lr,us,j'⟩ := h
  obtain ⟨t,at',tb,pt,tq,rt,ts⟩ := IntrinsicCharts.common ab c.1 c.2.1 c.2.2 lp uq lr us
  obtain ⟨z,pz,rz,zt⟩ : ∃ z, le p z ∧ le r z ∧ lt z t := by
    by_cases h : p.v*r.d<r.v*p.d
    · exact ⟨r,weak h,refl _,rt⟩
    exact ⟨p,refl _,order h,pt⟩
  obtain ⟨v,vq,vs,tv⟩ : ∃ v, le v q ∧ le v s ∧ lt t v := by
    by_cases h : q.v*s.d<s.v*q.d
    · exact ⟨q,refl _,weak h,tq⟩
    exact ⟨s,order h,refl _,ts⟩
  obtain ⟨x,y,ax,xb,zx,xv,g⟩ := d t z v at' tb zt tv
  have ly := (i x y ax xb (tl pz zx) (tt xv vq) g).1
  have yn := (j' x y ax xb (tl rz zx) (tt xv vs) g).2
  have e := scale n.pos ly
  have f := scale l.pos yn
  apply unscale y.pos
  simp only [slide,switch,timesComm] at e f ⊢
  exact tri e f

theorem every (h : Thin G a b) (c : InDomain a b L U) (i : Nat) :
    ∃ x, values G a b L U i x := by
  obtain ⟨l,u,w,v⟩ := h L U c _ (positive i)
  exact ⟨_,l,u,w,v,rfl⟩

theorem supply (h : Thin G a b) (c : InDomain a b L U) : Supply (values G a b L U) := by
  intro i
  obtain ⟨x,w⟩ := every h c i
  exact ⟨x,i,Nat.le_refl _,w⟩

private theorem tail (ab : le a b) (d : Dense G a b) (c : InDomain a b L U)
    (hk : 0<k) : ∃ i, ∀ x, Late (values G a b L U) i x →
      ∃ l u, Band G a b L U l u ∧ le l x ∧ le x u ∧ ¬Sep k l u := by
  obtain ⟨i,e⟩ := oneRep hk
  refine ⟨i,?_⟩
  rintro x ⟨v,iv,l,u,f,small,rfl⟩
  obtain ⟨l',u'⟩ := halves (overlap ab d c f f)
  have w : k≤Int.ofNat v+1 := e.symm ▸ castLe (Nat.succ_le_succ iv)
  exact ⟨l,u,f,l',u',fun bad =>
    small (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) w))⟩

theorem cauchy (ab : le a b) (d : Dense G a b) (c : InDomain a b L U) :
    Cauchy (values G a b L U) := by
  intro k hk
  have p := mulPos (positive 1) hk
  obtain ⟨i,t⟩ := tail ab d c p
  refine ⟨i,?_⟩
  intro x y hx hy bad
  obtain ⟨l,u,f,lx,xu,lu⟩ := t x hx
  obtain ⟨m,n,g,my,yn,mn⟩ := t y hy
  have ln := overlap ab d c f g
  rcases RelationalTail.split bad n with h|h
  · exact mn (CutMesh.left p my h)
  exact lu (CutMesh.left p ln (CutMesh.right p xu h))

#print axioms overlap
#print axioms every
#print axioms supply
#print axioms cauchy

-- The eventual strict tests are precisely the open tests forced
-- by one rational bracket, not estimates with a chosen trajectory.
theorem tests (ab : le a b) (d : Dense G a b) (h : Thin G a b)
    (c : InDomain a b L U) : assignment G a b L U (values G a b L U) := by
  intro t
  have s' := supply h c
  constructor
  · constructor
    · rintro ⟨k,hk,n,f⟩
      have p := mulPos (positive 1) hk
      obtain ⟨i,e⟩ := tail ab d c p
      obtain ⟨x,hx⟩ := s' (n+i)
      obtain ⟨l,u,g,_,xu,lu⟩ := e x (RelationalTail.lower_cutoff (Nat.le_add_left _ _) hx)
      have v := f x (RelationalTail.lower_cutoff (Nat.le_add_right _ _) hx)
      exact ⟨l,u,g,RelationalTail.pos p ((RelationalTail.split v l).resolve_right
        (fun bad => lu (CutMesh.right p xu bad)))⟩
    rintro ⟨l,u,g,tl'⟩
    have p := mulPos (positive 1) (mulPos t.pos l.pos)
    obtain ⟨i,e⟩ := tail ab d c p
    refine ⟨_,p,i,?_⟩
    intro x hx
    obtain ⟨m,n,f,mx,_,mn⟩ := e _ hx
    exact (RelationalTail.split (gapSep tl') x).resolve_right
      (fun bad => mn (CutMesh.left p mx (CutMesh.right p (overlap ab d c g f) bad)))
  constructor
  · rintro ⟨k,hk,n,f⟩
    have p := mulPos (positive 1) hk
    obtain ⟨i,e⟩ := tail ab d c p
    obtain ⟨x,hx⟩ := s' (n+i)
    obtain ⟨l,u,g,lx,_,lu⟩ := e x (RelationalTail.lower_cutoff (Nat.le_add_left _ _) hx)
    have v := f x (RelationalTail.lower_cutoff (Nat.le_add_right _ _) hx)
    exact ⟨l,u,g,RelationalTail.pos p ((RelationalTail.split v u).resolve_left
      (fun bad => lu (CutMesh.left p lx bad)))⟩
  rintro ⟨l,u,g,ut⟩
  have p := mulPos (positive 1) (mulPos u.pos t.pos)
  obtain ⟨i,e⟩ := tail ab d c p
  refine ⟨_,p,i,?_⟩
  intro x hx
  obtain ⟨m,n,f,_,xn,mn⟩ := e _ hx
  exact (RelationalTail.split (gapSep ut) x).resolve_left
    (fun bad => mn (CutMesh.left p (overlap ab d c f g) (CutMesh.right p xn bad)))

theorem ordered (G : Graph) (a b : Value) :
    Ordered (assignment G a b) (assignment G a b) a b := by
  intro L U _ _ _ Y Z y z sy sz cy cz
  exact (RelationalTail.compare_iff sy sz cy cz).mpr (fun t v => (z t).1.mpr ((y t).1.mp v))

theorem rational (ab : le a b) (d : Dense G a b) (h : Thin G a b)
    (ax : le a x) (xb : le x b) (g : G x y) :
    Ready (values G a b (rat x).L (rat x).U) ∧
    Agree (values G a b (rat x).L (rat x).U) (constant y) := by
  have c : InDomain a b (rat x).L (rat x).U :=
    ⟨(rat x).core,fun _ v => tt v ax,fun _ v => tl xb v⟩
  refine ⟨⟨supply h c,cauchy ab d c⟩,?_⟩
  have near (k : Int) (hk : 0<k) :
      ∃ i, ∀ z, Late (values G a b (rat x).L (rat x).U) i z → ¬Sep k y z ∧ ¬Sep k z y := by
    obtain ⟨i,e⟩ := tail ab d c hk
    refine ⟨i,?_⟩
    intro z hz
    obtain ⟨l,u,⟨p,q,px,xq,f⟩,lz,zu,lu⟩ := e _ hz
    obtain ⟨ly,yu⟩ := f x y ax xb px xq g
    exact ⟨fun bad => lu (CutMesh.left hk ly (CutMesh.right hk zu bad)),
      fun bad => lu (CutMesh.left hk lz (CutMesh.right hk yu bad))⟩
  constructor <;> intro k hk <;> obtain ⟨i,e⟩ := near k hk <;> refine ⟨i,?_⟩
  · rintro z w hz ⟨_,_,r⟩
    change w=y at r
    exact r.symm ▸ (e z hz).1
  rintro w z ⟨_,_,r⟩ hz
  change w=y at r
  exact r.symm ▸ (e z hz).2

#print axioms tests
#print axioms ordered
#print axioms rational

theorem continuous (ab : le a b) (d : Dense G a b) (h : Thin G a b)
    (c : InDomain a b L U) (e : ∀ t, (Lower X t ↔ L t) ∧ (Upper X t ↔ U t)) :
    Continuous (assignment G a b) a b X (values G a b L U) := by
  intro l u yl yu
  have z := tests ab d h c
  obtain ⟨m,n,⟨p,q,lp,uq,f⟩,lm⟩ := (z l).1.mp yl
  obtain ⟨i,o,⟨r,s,lr,us,g⟩,ou⟩ := (z u).2.mp yu
  obtain ⟨v,lv,pv,rv⟩ : ∃ v, L v ∧ le p v ∧ le r v := by
    by_cases t : p.v*r.d<r.v*p.d
    · exact ⟨r,lr,weak t,refl _⟩
    exact ⟨p,lp,refl _,order t⟩
  obtain ⟨w,uw,wq,ws⟩ : ∃ w, U w ∧ le w q ∧ le w s := by
    by_cases t : q.v*s.d<s.v*q.d
    · exact ⟨q,uq,refl _,weak t⟩
    exact ⟨s,us,order t,refl _⟩
  refine ⟨v,w,(e _).1.mpr lv,(e _).2.mpr uw,?_⟩
  intro M N core lo hi mv nw
  have c' : InDomain a b M N := ⟨core,lo,hi⟩
  have t := tests ab d h c'
  exact ⟨_,t,supply h c',cauchy ab d c',
    (t l).1.mpr ⟨m,n,⟨p,q,CutAudit.down core pv mv,CutAudit.up core wq nw,f⟩,lm⟩,
    (t u).2.mpr ⟨i,o,⟨r,s,CutAudit.down core rv mv,CutAudit.up core ws nw,g⟩,ou⟩⟩

theorem pointwise (ab : le a b) (d : Dense G a b) (h : Thin G a b) :
    IntrinsicCharts.Pointwise (assignment G a b) a b := by
  intro L U z lo hi
  obtain ⟨p,pa⟩ := (rat a).left
  obtain ⟨q,bq⟩ := (rat b).right
  let t : CutHost.Point := ⟨L,U,z,⟨p,lo _ pa⟩,⟨q,hi _ bq⟩⟩
  have e := (name_exact t).2.2
  have c : InDomain a b L U := ⟨z,lo,hi⟩
  exact ⟨name t,_,e,supply h c,cauchy ab d c,continuous ab d h c e⟩

theorem frame (ab : lt a b) (bar : Bar a b) (d : Dense G a b) (h : Thin G a b) :
    Frame (assignment G a b) a b :=
  IntrinsicCharts.continuous_frame ab bar (ordered _ _ _) (pointwise (weak ab) d h)

theorem forward (ab : lt a b) (bar : Bar a b) (d : Dense G a b) (h : Thin G a b)
    (cx : Center a b X) :
    let A := acc (frame ab bar d h)
    let Y := values G a b (Lower X) (Upper X)
    Ready Y ∧ ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧ ∀ U V, Center a b U → Center a b V →
      Close m X U → Close m X V → Apart U V →
      Ready (A U) ∧ Ready (A V) ∧ Ready (rate U (A U) V (A V)) ∧
      Close k Y (rate U (A U) V (A V)) := by
  have c : InDomain a b (Lower X) (Upper X) :=
    ⟨MetricChart.core cx.1 cx.2.1,cx.2.2⟩
  have sy : Ready (values G a b (Lower X) (Upper X)) := ⟨supply h c,cauchy (weak ab) d c⟩
  exact ⟨sy,fun _ hk => IntrinsicReal.metric (weak ab) (frame ab bar d h)
    (continuous (weak ab) d h c (fun _ => ⟨Iff.rfl,Iff.rfl⟩)) cx.1 sy hk⟩

#print axioms continuous
#print axioms pointwise
#print axioms frame
#print axioms forward
end RationalDensity
