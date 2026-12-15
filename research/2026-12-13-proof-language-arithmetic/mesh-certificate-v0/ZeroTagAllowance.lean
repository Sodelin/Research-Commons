import UniformSignedTagAllowance
set_option autoImplicit false
namespace ZeroTagAllowance
open ModulusZone (Value)
open RationalDensity (Graph)
open WindowSlope (le area)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open AdjacentSplice (Same delta)
open EndpointMotion (add)
open RelationalTail (Family Late Supply Cauchy Below Sep lower_cutoff)
open OrdinaryTag (ordinary Sum)
open OrdinaryFreeSeam (Integrates)
open PiecewiseMesh (pair assemble)
open NamedGraph (constant)
open CutHost (Point)
open RealWindow (Span readings)
variable {a b x y z l u v M : Value} {k : Int} {G H : Graph}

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


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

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



private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]

private theorem scaleLe (xy : le x y) (lu : le l u) : le (area x y l) (area x y u) := by
  have h : 0≤delta y x := by
    have c := orderJoin xy (refl (-(x.v*y.d)))
    rw [inverse] at c
    exact c
  have f : delta y x * (l.v*u.d) ≤ delta y x * (u.v*l.d) := by
    by_cases p : 0<delta y x
    · exact scale p lu
    rw [anti (order p) h,zeroTimes,zeroTimes]
    exact refl _
  have q := scale (mulPos y.pos x.pos) f
  dsimp only [le,area]
  simp only [slide,timesComm,switch] at q ⊢
  exact q


variable {K : Graph}

def Covered (H G K : Graph) (a b : Value) :=
  ∀ t w, le a t → le t b → H t w → ∃ v m, G t v ∧ K t m ∧ le w (add v m) ∧ le v (add w m)

theorem retag (g : Covered H G K a b) (r : Sum H k x y v) (ax : le a x) (yb : le y b) :
    ∃ w m, Sum G k x y w ∧ Sum K k x y m ∧ le v (add w m) ∧ le w (add v m) := by
  induction r with
  | @leaf x y t v xy fine xt ty tag =>
    obtain ⟨w,m,hw,hm,h1,h2⟩ := g t v (trans ax xt) (trans ty yb) tag
    exact ⟨_,_,.leaf xy fine xt ty hw,.leaf xy fine xt ty hm,
      GaugeReplay.carryLe rfl (GaugeLedger.linear _ _ _ _) (scaleLe (weak xy) h1),
      GaugeReplay.carryLe rfl (GaugeLedger.linear _ _ _ _) (scaleLe (weak xy) h2)⟩
  | join p q L R =>
    obtain ⟨l,m,hl,hm,s,u⟩ := L ax (trans (weak (OrdinaryTag.positive_span q)) yb)
    obtain ⟨r,n,hr,hn,t,v⟩ := R (trans ax (weak (OrdinaryTag.positive_span p))) yb
    have h := both s t
    have h' := both u v
    rw [exchange] at h h'
    exact ⟨_,_,.join hl hr,.join hm hn,h,h'⟩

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
  

open MovingWindow (Near atom)
open NamedGraph (Agree)

private theorem zero_add_same (x : Value) : Same (add (atom 0) x) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,comm 0,Int.add_zero,Int.one_mul]

private theorem nearOf {u w m : Value} {j : Int} (hj : 0<j)
    (a : le u (add w m)) (b : le w (add u m)) (z : ¬Sep j (atom 0) m) : Near j u w := by
  have h {x y : Value} (f : le y (add x m)) (k : Sep j x y) : False := by
    have v := CutMesh.right hj f k
    rw [sym x m] at v
    have d := GaugeReplay.carrySep ((zero_add_same x).symm) (show Same (add m x) (add m x) from rfl) v
    exact z ((shiftSep _ _ _ _).mp d)
  exact ⟨h b,h a⟩

def UpperZero (K : Graph) (a b : Value) := Below (ordinary K a b) (constant (atom 0))

theorem close (p : Covered H G K a b) (z : UpperZero K a b) {j : Int} (hj : 0<j) :
    ∃ n, ∀ v, Late (ordinary H a b) n v →
      ∃ w, Late (ordinary G a b) n w ∧ Near j v w := by
  obtain ⟨n,q⟩ := z j hj
  refine ⟨n,?_⟩
  rintro v ⟨i,ni,r⟩
  obtain ⟨w,m,hw,hm,l,u⟩ := retag p r (refl _) (refl _)
  exact ⟨w,⟨i,ni,hw⟩,nearOf hj l u (q m _ ⟨i,ni,hm⟩ ⟨n,Nat.le_refl _,rfl⟩)⟩

def Arbitrary (H G : Graph) (a b : Value) :=
  ∀ j : Int, 0<j → ∃ K, Covered H G K a b ∧ ∃ n, ∀ w, Late (ordinary K a b) n w → ¬Sep j (atom 0) w

private theorem mesh_close (p : Arbitrary H G a b) {j : Int} (hj : 0<j) :
    ∃ n, ∀ u, n≤u → ∀ v, Late (ordinary H a b) u v →
      ∃ w, Late (ordinary G a b) u w ∧ Near j v w := by
  obtain ⟨K,p,n,q⟩ := p j hj
  refine ⟨n,?_⟩
  rintro u nu v ⟨i,ni,r⟩
  obtain ⟨w,m,hw,hm,l,r'⟩ := retag p r (refl _) (refl _)
  exact ⟨w,⟨i,ni,hw⟩,nearOf hj l r' (q m ⟨i,Nat.le_trans nu ni,hm⟩)⟩

theorem agree (g : Integrates G a b) (p : Arbitrary H G a b) :
    Agree (ordinary H a b) (ordinary G a b) := by
  have c := MixedCriterion.law g.2
  have both (j : Int) (hj : 0<j) : ∃ n, ∀ v w,
      Late (ordinary H a b) n v → Late (ordinary G a b) n w → Near j v w := by
    have hd := mulPos (positive 1) hj
    obtain ⟨n,f⟩ := mesh_close p hd
    obtain ⟨m,e⟩ := c _ hd
    refine ⟨n+m,?_⟩
    intro v w hv hw
    have r := Nat.le_add_right n m
    have t := Nat.le_add_left m n
    obtain ⟨u,hu,vu⟩ := f _ r v hv
    have us := lower_cutoff t hu
    have ws := lower_cutoff t hw
    exact TubeAtlas.near_join vu ⟨e w u ws us,e u w us ws⟩
  exact ⟨fun j hj => by obtain ⟨n,e⟩ := both j hj; exact ⟨n,fun v w p q=>(e v w p q).2⟩,
    fun j hj => by obtain ⟨n,e⟩ := both j hj; exact ⟨n,fun w v q p=>(e v w p q).1⟩⟩

theorem integrates (g : Integrates G a b) (h : Supply (ordinary H a b)) (p : Arbitrary H G a b) :
    Integrates H a b := by
  have e := agree g p
  exact ⟨h,CleanCut.cut h (NamedGraph.trans g.1 e ⟨e.2,e.1⟩).1⟩

#print axioms zero_add_same
#print axioms nearOf
#print axioms retag
#print axioms close
#print axioms agree
#print axioms integrates
end ZeroTagAllowance

