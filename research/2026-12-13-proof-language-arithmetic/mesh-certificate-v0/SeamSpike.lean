import PolygonMesh
set_option autoImplicit false
namespace SeamSpike
open FreeSeam
open MixedMesh
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open StepMesh (Step Grid Sample total budget ordered)
open RationalDensity (Graph Uniform Dense)
open RelationalTail (Family Late Supply Cauchy Lower Upper)
open GaugeLedger (unit linear telescope)
open MovingWindow (Near)
open IntrinsicCharts (Trace compare)
open MovingSeam (Exact PlusCuts)
open GaugeBalls (low high)
variable {a b c d x y z p q r l u : Value} {i j k : Int}

-- Rational order arithmetic from IntrinsicGauge.
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _

private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h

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

open AdjacentSplice (delta Same)
open RelationalTail (Sep)

private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _

private theorem shiftSep (x y z : Value) (k : Int) :
    Sep k (add x z) (add y z) ↔ Sep k x y := by
  have e (a b c : Int) : a+c-(b+c)=a-b := by
    rw [Int.sub_eq_add_neg,flipSum,shuffle,inverse,Int.add_zero]; rfl
  dsimp only [RelationalTail.Sep,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix y.v,mix x.v,mix z.v y.d,mix z.v x.d,
    e,←subTimes,←slide k,mix x.d z.d,
    timesComm (x.d*y.d),timesComm (k*_)]
  have d := mulPos z.pos z.pos
  exact ⟨fun h => unscale d h,fun h => scale d h⟩

variable {G H : Graph} {v w f g t s : Value}
open RelationalTail (lower_cutoff)
open PiecewiseMesh (pair assemble)
open AdjacentSplice (delta)


-- Extra graph values may be attached at precisely one rational seam.
-- No agreement of either graph there and no continuity are required.
variable {m : Int} {B : Value → Prop}
def aug (b : Value) (G H : Graph) (B : Value → Prop) : Graph :=
  fun x v => glue b G H x v ∨ (x=b ∧ B v)

theorem keepAug (e : Block (glue b G H) a c k x y v) :
    Block (aug b G H B) a c k x y v :=
  keep e (fun _ _ p q t _ _ _ _ => ⟨p,q,.inl t⟩)

-- Cut at the two edges of a narrow strip, keep the two exterior readings
-- exactly, and refill only the strip. Works with arbitrarily many leaves
-- in that strip and with near-tags, including zero-width cells.
theorem retag (ab : lt a b) (bc : lt b c) (d : Dense G a b) (e : Dense H b c)
    (w : Local (aug b G H B) a b c l u m)
    (hm : 0<m) (hj : 0<j) (ik : a.d*b.d≤k) (jk : b.d*c.d≤k)
    (f : 2*m≤k) (t0 : 2*(2*m)<k) (g : 2*(j*delta u l)<k)
    (h : Block (aug b G H B) a c k a c v) :
    ∃ p q, Block G a b k a b p ∧ Block H b c k b c q ∧ Near j v (add p q) := by
  have hk := tri (mulPos a.pos b.pos) ik
  let r := low b k hk
  let s := high b k hk
  obtain ⟨⟨ar,rb,bs,sc⟩,i,t,z⟩ := StepMesh.strip ab bc hk ik jk g
  obtain ⟨x,y,L,R,u₁,u₂⟩ := divide hk h ar (trans (weak rb) (weak bc))
  obtain ⟨y',z',M,N,v₁,v₂⟩ := divide hk R (trans (weak rb) (weak bs)) sc
  have A : Block G a b k a r x := by
    apply keep L
    intro x w ax xc g o ao or' n
    rcases g with (⟨xb,g⟩|⟨bx,_⟩)|⟨rfl,_⟩
    · exact ⟨ax,xb,g⟩
    · exact False.elim (n.1 (CutMesh.left hk or' (CutMesh.right hk bx i)))
    exact False.elim (n.1 (CutMesh.left hk or' i))
  have C : Block H b c k s c z' := by
    apply keep N
    intro x w ax xc g o so oc n
    rcases g with (⟨xb,_⟩|⟨bx,g⟩)|⟨rfl,_⟩
    · exact False.elim (n.2 (CutMesh.left hk xb (CutMesh.right hk so t)))
    · exact ⟨bx,xc,g⟩
    exact False.elim (n.2 (CutMesh.right hk so t))
  obtain ⟨p⟩ := StepMesh.supply (weak rb) k
  obtain ⟨q⟩ := StepMesh.supply (weak bs) k
  obtain ⟨a',P⟩ := readable d hk ar (refl _) p
  obtain ⟨c',Q⟩ := readable e hk (refl _) sc q
  have BL : Block G a b k r b a' := ⟨_,P⟩
  have D : Block H b c k b s c' := ⟨_,Q⟩
  have W : Block (aug b G H B) a c k r s (add a' c') :=
    keepAug (join (embedL (weak bc) BL) (embedR (weak ab) D))
  refine ⟨_,_,join A BL,join D C,?_⟩
  rw [assoc,←assoc a']
  have narrow := (StepMesh.strip ab bc hk ik jk (j:=2*m) t0).2.2.2
  have old := strip_bound M w hm f narrow (weak rb) (weak bs)
  have new := strip_bound W w hm f narrow (weak rb) (weak bs)
  have small := BoundedSeam.small (trans (weak rb) (weak bs)) z
    (show j*delta u l≤j*delta u l from refl _)
  have o₁ := trans (monotone x v₁) u₁
  have o₂ := trans u₂ (monotone x v₂)
  constructor
  · intro bad
    have d' := CutMesh.left hj o₁ bad
    rw [sym x,sym x] at d'
    have c := (shiftSep _ _ _ _).mp ((shiftSep _ _ _ _).mp d')
    exact small (CutMesh.left hj old.1 (CutMesh.right hj new.2 c))
  intro bad
  have d' := CutMesh.right hj o₂ bad
  rw [sym x,sym x] at d'
  have c := (shiftSep _ _ _ _).mp ((shiftSep _ _ _ _).mp d')
  exact small (CutMesh.left hj new.1 (CutMesh.right hj old.2 c))

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem cofinal (k : Int) : ∃ n, k≤stage n := by
  by_cases h : 0<k
  · obtain ⟨n,e⟩ := oneRep h
    exact ⟨n,e.symm ▸ refl _⟩
  exact ⟨0,tri (order h) (weak (positive 0))⟩




open RelationalTail (Sep)
private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)


open PiecewiseMesh (pair assemble)
open RelationalTail (lower_cutoff)
open CutShape (IsCut)

private theorem combine {P Q : Nat → Prop}
    (p : ∃ n, ∀ i, n≤i → P i) (q : ∃ n, ∀ i, n≤i → Q i) :
    ∃ n, ∀ i, n≤i → P i ∧ Q i := by
  obtain ⟨n,h⟩ := p
  obtain ⟨m,t⟩ := q
  exact ⟨n+m,fun i e => ⟨h i (Nat.le_trans (Nat.le_add_right _ _) e),
    t i (Nat.le_trans (Nat.le_add_left _ _) e)⟩⟩

private theorem ceiling (k : Int) : ∃ n, ∀ i, n≤i → k≤stage i := by
  obtain ⟨n,e⟩ := cofinal k
  exact ⟨n,fun i h => tri e (stageLe h)⟩

theorem approximate (ab : lt a b) (bc : lt b c) (d : Dense G a b) (e : Dense H b c)
    (w : Local (aug b G H B) a b c l u m) (hm : 0<m) (hj : 0<j) (n : Nat) :
    ∃ i, ∀ v, Late (base (aug b G H B) a c) i v →
      ∃ t, Late (pair (base G a b) (base H b c)) n t ∧ Near j v t := by
  obtain ⟨i,p⟩ := combine (combine (ceiling (a.d*b.d)) (ceiling (b.d*c.d)))
    (combine (ceiling (2*m)) (combine (ceiling (2*(2*m)+1)) (ceiling (2*(j*delta u l)+1))))
  refine ⟨n+i,?_⟩
  rintro v ⟨k,t,h⟩
  obtain ⟨⟨r,s⟩,g,f,o⟩ := p k (Nat.le_trans (Nat.le_add_left _ _) t)
  obtain ⟨x,y,l',u',near⟩ := retag ab bc d e w hm hj r s g f o h
  have nk := Nat.le_trans (Nat.le_add_right _ _) t
  exact ⟨_,assemble ⟨k,nk,l'⟩ ⟨k,nk,u'⟩,near⟩

theorem exactBoth (B : Value → Prop) (ab : le a b) (bc : le b c) (d : Dense G a b) (e : Dense H b c) :
    Exact (base G a b) (base H b c) (base (aug b G H B) a c) := by
  intro n
  obtain ⟨p⟩ := StepMesh.supply ab (stage n)
  obtain ⟨q⟩ := StepMesh.supply bc (stage n)
  obtain ⟨x,u⟩ := readable d (positive n) (refl _) (refl _) p
  obtain ⟨y,v⟩ := readable e (positive n) (refl _) (refl _) q
  exact ⟨x,y,⟨n,Nat.le_refl _,p,u⟩,⟨n,Nat.le_refl _,q,v⟩,⟨n,Nat.le_refl _,
    keepAug (join (embedL bc ⟨p,u⟩) (embedR ab ⟨q,v⟩) )⟩⟩

theorem integral (ab : lt a b) (bc : lt b c) (d : Dense G a b) (e : Dense H b c)
    (w : Local (aug b G H B) a b c l u m) (hm : 0<m)
    (p : Cauchy (base G a b)) (q : Cauchy (base H b c)) :
    Supply (base (aug b G H B) a c) ∧ Cauchy (base (aug b G H B) a c) ∧
    IsCut (base (aug b G H B) a c) ∧
    PlusCuts (base G a b) (base H b c) (base (aug b G H B) a c) := by
  have whole : Cauchy (base (aug b G H B) a c) := by
    intro k hk
    have h := mulPos (positive 1) hk
    have i := mulPos (positive 1) h
    obtain ⟨n,t⟩ := PiecewiseMesh.close p q _ i
    obtain ⟨r,s⟩ := approximate ab bc d e w hm i n
    obtain ⟨f,g⟩ := approximate ab bc d e w hm h n
    refine ⟨r+f,?_⟩
    intro x y hx hy bad
    obtain ⟨z,bz,_,zx⟩ := s x (lower_cutoff (Nat.le_add_right _ _) hx)
    obtain ⟨v,bv,yv,_⟩ := g y (lower_cutoff (Nat.le_add_left _ _) hy)
    exact t z v bz bv ((RelationalTail.split
      ((RelationalTail.split bad v).resolve_left yv) z).resolve_right zx)
  obtain ⟨_,_,s,r⟩ := PureSeam.exact_cuts (exactBoth B (weak ab) (weak bc) d e) p q whole
  exact ⟨s,whole,CleanCut.cut s whole,r⟩


#print axioms retag
#print axioms approximate
#print axioms exactBoth
#print axioms integral

def Bounded (B : Value → Prop) := ∃ l u, ∀ t, B t → le l t ∧ le t u

theorem union {C : Value → Prop} (h : Bounded B) (q : Bounded C) :
    Bounded (fun t => B t ∨ C t) := by
  obtain ⟨l,u,e⟩ := h
  obtain ⟨x,y,f⟩ := q
  obtain ⟨m,ml,mx,_⟩ := BoundedSeam.smaller l x
  have higher : ∃ z, le u z ∧ le y z := by
    by_cases h : u.v*y.d<y.v*u.d
    · exact ⟨y,weak h,refl _⟩
    exact ⟨u,refl _,order h⟩
  obtain ⟨n,un,yn⟩ := higher
  refine ⟨m,n,?_⟩
  rintro t (g|g)
  · exact ⟨trans ml (e t g).1,trans (e t g).2 un⟩
  exact ⟨trans mx (f t g).1,trans (f t g).2 yn⟩

theorem stable (p : FreePlan.Regular G a b) (q : FreePlan.Regular H b c)
    (t : Bounded B) : Cauchy (base (aug b G H B) a c) := by
  obtain ⟨⟨ac,s,r,_⟩,_⟩ := FreePlan.join p q
  obtain ⟨l,u,w⟩ := FixedBox.global ac s r
  have h : Bounded (fun v => ∃ x, le a x ∧ le x c ∧ glue b G H x v) :=
    ⟨l,u,fun _ ⟨_,g,e,z⟩ => w _ _ g e z⟩
  obtain ⟨m,n,f⟩ := union h t
  have j : Local (aug b G H B) a b c m n 1 := by
    rintro x v ax xc (g|⟨_,g⟩) _
    · exact f _ (.inl ⟨_,ax,xc,g⟩)
    exact f _ (.inr g)
  exact (integral p.1 q.1 (MixedCriterion.support p.2.1).2
    (MixedCriterion.support q.2.1).2 j (positive 0) p.2.2.1 q.2.2.1).2.1

-- Any supply of readings embedded (up to rational equality) in an
-- already Cauchy family converges to precisely its two strict cuts.
theorem squeeze {L R : Family} (s : Supply L) (q : Cauchy R) (link : SegmentMesh.Link L R) :
    Cauchy L ∧ NamedGraph.Agree L R := by
  have f : RelationalTail.Below L R := by
    intro k hk
    obtain ⟨n,t⟩ := q k hk
    refine ⟨n,?_⟩
    intro x y hx hy bad
    obtain ⟨_,p,e⟩ := link n x hx
    exact t _ _ p hy (GaugeReplay.carrySep (x:=y) (a:=y) rfl e bad)
  have g : RelationalTail.Below R L := by
    intro k hk
    obtain ⟨n,t⟩ := q k hk
    refine ⟨n,?_⟩
    intro x y hx hy bad
    obtain ⟨_,p,e⟩ := link n y hy
    exact t _ _ hx p (GaugeReplay.carrySep e (y:=x) (b:=x) rfl bad)
  have sup : Supply R := by
    intro n
    obtain ⟨_,h⟩ := s n
    obtain ⟨_,e,_⟩ := link n _ h
    exact ⟨_,e⟩
  exact ⟨(NamedGraph.trans sup (P:=L) (R:=L) ⟨f,g⟩ ⟨g,f⟩).1,f,g⟩

theorem identify {L : Family} (p : FreePlan.Regular G a b) (q : FreePlan.Regular H b c)
    (t : Bounded B) (s : Supply L) (link : SegmentMesh.Link L (base (aug b G H B) a c)) :
    Cauchy L ∧ NamedGraph.Agree L (base (glue b G H) a c) := by
  have stable' := stable p q t
  have u := (FreePlan.join p q).1.2.1
  have f : SegmentMesh.Link (base (glue b G H) a c) (base (aug b G H B) a c) := by
    rintro n z ⟨i,h,e⟩
    exact ⟨z,⟨i,h,keepAug e⟩,rfl⟩
  have sup : Supply (base (aug b G H B) a c) := by
    intro n
    obtain ⟨_,h⟩ := s n
    obtain ⟨_,e,_⟩ := link n _ h
    exact ⟨_,e⟩
  obtain ⟨d,e⟩ := squeeze s stable' link
  obtain ⟨_,l,r⟩ := squeeze u stable' f
  exact ⟨d,NamedGraph.trans sup e ⟨r,l⟩⟩

#print axioms union
#print axioms stable
#print axioms squeeze
#print axioms identify
end SeamSpike
