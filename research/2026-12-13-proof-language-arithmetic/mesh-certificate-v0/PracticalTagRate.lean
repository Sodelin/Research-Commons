import RepresentedRateBudget
set_option autoImplicit false
namespace PracticalTagRate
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


private theorem often_below {L R : Family} (c : Cauchy L) (d : Cauchy R)
    (w : ∀ n j, 0<j → ∃ x y, Late L n x ∧ Late R n y ∧ ¬Sep j y x) : Below L R := by
  intro j hj
  have t := mulPos (positive 1) hj
  have v := mulPos (positive 1) t
  obtain ⟨n,f⟩ := c _ v
  obtain ⟨m,g⟩ := d _ t
  obtain ⟨a,b,ha,hb,p⟩ := w (n+m) _ v
  refine ⟨n+m,?_⟩
  intro x y hx hy bad
  have u := (RelationalTail.split bad b).resolve_left (g b y (lower_cutoff (Nat.le_add_left _ _) hb)
    (lower_cutoff (Nat.le_add_left _ _) hy))
  exact f x a (lower_cutoff (Nat.le_add_right _ _) hx)
    (lower_cutoff (Nat.le_add_right _ _) ha) ((RelationalTail.split u a).resolve_left p)



def Coupled (G H : Graph) (M a b : Value) :=
  ∀ t w, le a t → le t b → H t w →
    ∃ v, G t v ∧ le w (add v M) ∧ le v (add w M)

theorem retag (g : Coupled G H M a b) (r : Sum H k x y v) (ax : le a x) (yb : le y b) :
    ∃ w, Sum G k x y w ∧ le v (add w (area x y M)) ∧ le w (add v (area x y M)) := by
  induction r with
  | @leaf x y t v xy fine xt ty tag =>
    obtain ⟨w,hw,h1,h2⟩ := g t v (trans ax xt) (trans ty yb) tag
    exact ⟨_,.leaf xy fine xt ty hw,
      GaugeReplay.carryLe rfl (GaugeLedger.linear _ _ _ _) (scaleLe (weak xy) h1),
      GaugeReplay.carryLe rfl (GaugeLedger.linear _ _ _ _) (scaleLe (weak xy) h2)⟩
  | join p q L R =>
    obtain ⟨l,hl,s,t⟩ := L ax (trans (weak (OrdinaryTag.positive_span q)) yb)
    obtain ⟨r,hr,m,n⟩ := R (trans ax (weak (OrdinaryTag.positive_span p))) yb
    have h1 := both s m
    have h2 := both t n
    rw [exchange] at h1 h2
    exact ⟨_,.join hl hr,GaugeReplay.carryLe rfl (GaugeReplay.carryAdd rfl (GaugeLedger.telescope _ _ _ _)) h1,
      GaugeReplay.carryLe rfl (GaugeReplay.carryAdd rfl (GaugeLedger.telescope _ _ _ _)) h2⟩

theorem rational (g : Integrates G a b) (h : Integrates H a b) (e : Coupled G H M a b) :
    TiledRateBudget.HasRate G H M a b := by
  intro x y ax xy yb
  have gg := (IntrinsicNamedAddition.restrict g ax xy yb).1
  have hh := (IntrinsicNamedAddition.restrict h ax xy yb).1
  have cG := MixedCriterion.law gg.2
  have cH := MixedCriterion.law hh.2
  have c : Cauchy (constant (area x y M)) := by
    intro j hj
    refine ⟨0,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ e
    exact noLt (refl _) (RelationalTail.pos hj e)
  constructor
  · apply often_below cG (PiecewiseMesh.close cH c)
    intro n j hj
    obtain ⟨w,i,ni,p⟩ := hh.1 n
    obtain ⟨v,q,wv,vw⟩ := retag e p ax yb
    exact ⟨v,add w (area x y M),⟨i,ni,q⟩,assemble ⟨i,ni,p⟩ ⟨n,Nat.le_refl _,rfl⟩,
      fun b=>noLt vw (RelationalTail.pos hj b)⟩
  · apply often_below cH (PiecewiseMesh.close cG c)
    intro n j hj
    obtain ⟨w,i,ni,p⟩ := hh.1 n
    obtain ⟨v,q,wv,vw⟩ := retag e p ax yb
    exact ⟨w,add v (area x y M),⟨i,ni,p⟩,assemble ⟨i,ni,q⟩ ⟨n,Nat.le_refl _,rfl⟩,
      fun b=>noLt wv (RelationalTail.pos hj b)⟩

theorem represented (g : Integrates G a b) (h : Integrates H a b) (e : Coupled G H M a b)
    {X Y : Point} (s : Span a b X Y) :
    RepresentedRateBudget.RateOrder (RepresentedRateBudget.weight M a b X Y)
      (readings G a b X Y) (readings H a b X Y) :=
  RepresentedRateBudget.represented g h s (rational g h e)

#print axioms retag
#print axioms rational
#print axioms represented
end PracticalTagRate
