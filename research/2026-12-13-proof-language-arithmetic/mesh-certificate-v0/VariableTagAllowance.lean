import SignedTagComparison
set_option autoImplicit false
namespace VariableTagAllowance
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




variable {K : Graph}

def Covered (H G K : Graph) (a b : Value) :=
  ∀ t w, le a t → le t b → H t w → ∃ v m, G t v ∧ K t m ∧ le w (add v m)

theorem retag (g : Covered H G K a b) (r : Sum H k x y v) (ax : le a x) (yb : le y b) :
    ∃ w m, Sum G k x y w ∧ Sum K k x y m ∧ le v (add w m) := by
  induction r with
  | @leaf x y t v xy fine xt ty tag =>
    obtain ⟨w,m,hw,hm,h1⟩ := g t v (trans ax xt) (trans ty yb) tag
    exact ⟨_,_,.leaf xy fine xt ty hw,.leaf xy fine xt ty hm,
      GaugeReplay.carryLe rfl (GaugeLedger.linear _ _ _ _) (scaleLe (weak xy) h1)⟩
  | join p q L R =>
    obtain ⟨l,m,hl,hm,s⟩ := L ax (trans (weak (OrdinaryTag.positive_span q)) yb)
    obtain ⟨r,n,hr,hn,t⟩ := R (trans ax (weak (OrdinaryTag.positive_span p))) yb
    have h := both s t
    rw [exchange] at h
    exact ⟨_,_,.join hl hr,.join hm hn,h⟩

theorem rational (g : Integrates G a b) (h : Integrates H a b) (c : Integrates K a b)
    (e : Covered H G K a b) (ax : le a x) (xy : lt x y) (yb : le y b) :
    Below (ordinary H x y) (pair (ordinary G x y) (ordinary K x y)) := by
  have gg := (IntrinsicNamedAddition.restrict g ax xy yb).1
  have hh := (IntrinsicNamedAddition.restrict h ax xy yb).1
  have kk := (IntrinsicNamedAddition.restrict c ax xy yb).1
  apply often_below (MixedCriterion.law hh.2) (PiecewiseMesh.close (MixedCriterion.law gg.2) (MixedCriterion.law kk.2))
  intro n j hj
  obtain ⟨w,i,ni,p⟩ := hh.1 n
  obtain ⟨v,m,q,hm,wv⟩ := retag e p ax yb
  exact ⟨w,add v m,⟨i,ni,p⟩,assemble ⟨i,ni,q⟩ ⟨i,ni,hm⟩,fun b=>noLt wv (RelationalTail.pos hj b)⟩

open MixedMesh (stage)
open NamedCompletedSeams (completed Anchor)
variable {X Y : Point}
private theorem chain {F G H : Family} (s : Supply G) (p : Below F G) (q : Below G H) : Below F H := by
  intro j hj
  have h := mulPos (positive 1) hj
  obtain ⟨i,f⟩ := p _ h
  obtain ⟨k,g⟩ := q _ h
  obtain ⟨y,l⟩ := s (i+k)
  refine ⟨i+k,?_⟩
  intro x z hx hz e
  exact (RelationalTail.split e y).elim
    (g y z (lower_cutoff (Nat.le_add_left k i) l) (lower_cutoff (Nat.le_add_left k i) hz))
    (f x y (lower_cutoff (Nat.le_add_right i k) hx) (lower_cutoff (Nat.le_add_right i k) l))


theorem represented (g : Integrates G a b) (h : Integrates H a b) (c : Integrates K a b)
    (s : Span a b X Y) (p : Covered H G K a b) :
    Below (readings H a b X Y) (pair (readings G a b X Y) (readings K a b X Y)) := by
  have eg := IntrinsicNamedAddition.self_exact g
  have eh := IntrinsicNamedAddition.self_exact h
  have ek := IntrinsicNamedAddition.self_exact c
  have sg := IntrinsicNamedAddition.self_supplied g
  have sh := IntrinsicNamedAddition.self_supplied h
  have sk := IntrinsicNamedAddition.self_supplied c
  have d := (OrdinaryTag.supply.mp g.1).2
  have cG := NamedCompletedSeams.cauchy g eg sg s
  have cH := NamedCompletedSeams.cauchy h eh sh s
  have cK := NamedCompletedSeams.cauchy c ek sk s
  have q : Below (completed a b X Y (ordinary H))
      (pair (completed a b X Y (ordinary G)) (completed a b X Y (ordinary K))) := by
    apply often_below cH (PiecewiseMesh.close cG cK)
    intro n j hj
    obtain ⟨x,y,_,_,ax,xy,yb,l,r,_,_⟩ := RealWindow.edges d s n
    have xx := NamedWindowTransfer.from_late l ⟨ax,Spike.Stack.transV (weak xy) yb⟩
    have yy := NamedWindowTransfer.from_late r ⟨Spike.Stack.transV ax (weak xy),yb⟩
    obtain ⟨m,e⟩ := rational g h c p ax xy yb j hj
    have G' := (IntrinsicNamedAddition.restrict g ax xy yb).1
    have H' := (IntrinsicNamedAddition.restrict h ax xy yb).1
    have K' := (IntrinsicNamedAddition.restrict c ax xy yb).1
    have anchor {B : Family} (s : Supply B) (c : Cauchy B) :
        ∃ u, Late B m u ∧ Anchor (stage n) B u := by
      obtain ⟨i,f⟩ := c (stage n) (positive n)
      obtain ⟨u,lu⟩ := s (i+m)
      have iu := lower_cutoff (Nat.le_add_right i m) lu
      exact ⟨u,lower_cutoff (Nat.le_add_left m i) lu,⟨i,fun z l=>⟨f z u l iu,f u z iu l⟩⟩⟩
    obtain ⟨u,lu,au⟩ := anchor G'.1 (MixedCriterion.law G'.2)
    obtain ⟨v,lv,av⟩ := anchor H'.1 (MixedCriterion.law H'.2)
    obtain ⟨w,lw,aw⟩ := anchor K'.1 (MixedCriterion.law K'.2)
    have u' : Late (completed a b X Y (ordinary G)) n u := ⟨n,Nat.le_refl _,x,y,xx,yy,xy,au⟩
    have v' : Late (completed a b X Y (ordinary H)) n v := ⟨n,Nat.le_refl _,x,y,xx,yy,xy,av⟩
    have w' : Late (completed a b X Y (ordinary K)) n w := ⟨n,Nat.le_refl _,x,y,xx,yy,xy,aw⟩
    exact ⟨_,_,v',assemble u' w',e _ _ lv (assemble lu lw)⟩
  have agrG := (NamedCompletedSeams.agreement g eg sg s).2
  have agrK := (NamedCompletedSeams.agreement c ek sk s).2
  have s' := PiecewiseMesh.supply.mpr ⟨NamedCompletedSeams.supply g eg sg s,
    NamedCompletedSeams.supply c ek sk s⟩
  exact chain s' (chain (NamedCompletedSeams.supply h eh sh s)
    (NamedCompletedSeams.agreement h eh sh s).1 q) (TiledRateBudget.pair_below agrG agrK)

#print axioms retag
#print axioms rational
#print axioms represented
end VariableTagAllowance
