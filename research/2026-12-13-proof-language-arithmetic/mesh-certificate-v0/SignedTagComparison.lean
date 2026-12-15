import PracticalTagRate
set_option autoImplicit false
namespace SignedTagComparison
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




def Dominates (H G : Graph) (a b : Value) :=
  ∀ t w, le a t → le t b → H t w → ∃ v, G t v ∧ le w v

theorem retag (g : Dominates H G a b) (r : Sum H k x y v) (ax : le a x) (yb : le y b) :
    ∃ w, Sum G k x y w ∧ le v w := by
  induction r with
  | @leaf x y t v xy fine xt ty tag =>
    obtain ⟨w,hw,h1⟩ := g t v (trans ax xt) (trans ty yb) tag
    exact ⟨_,.leaf xy fine xt ty hw,scaleLe (weak xy) h1⟩
  | join p q L R =>
    obtain ⟨l,hl,s⟩ := L ax (trans (weak (OrdinaryTag.positive_span q)) yb)
    obtain ⟨r,hr,m⟩ := R (trans ax (weak (OrdinaryTag.positive_span p))) yb
    exact ⟨_,.join hl hr,both s m⟩

theorem rational (g : Integrates G a b) (h : Integrates H a b) (e : Dominates H G a b)
    (ax : le a x) (xy : lt x y) (yb : le y b) : Below (ordinary H x y) (ordinary G x y) := by
  have gg := (IntrinsicNamedAddition.restrict g ax xy yb).1
  have hh := (IntrinsicNamedAddition.restrict h ax xy yb).1
  apply often_below (MixedCriterion.law hh.2) (MixedCriterion.law gg.2)
  intro n j hj
  obtain ⟨w,i,ni,p⟩ := hh.1 n
  obtain ⟨v,q,wv⟩ := retag e p ax yb
  exact ⟨w,v,⟨i,ni,p⟩,⟨i,ni,q⟩,fun b=>noLt wv (RelationalTail.pos hj b)⟩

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

theorem represented (g : Integrates G a b) (h : Integrates H a b) (s : Span a b X Y)
    (p : Dominates G H a b) : Below (readings G a b X Y) (readings H a b X Y) := by
  have eg := IntrinsicNamedAddition.self_exact g
  have eh := IntrinsicNamedAddition.self_exact h
  have sg := IntrinsicNamedAddition.self_supplied g
  have sh := IntrinsicNamedAddition.self_supplied h
  have d := (OrdinaryTag.supply.mp g.1).2
  have q : Below (completed a b X Y (ordinary G)) (completed a b X Y (ordinary H)) := by
    apply often_below (NamedCompletedSeams.cauchy g eg sg s)
      (NamedCompletedSeams.cauchy h eh sh s)
    intro n j hj
    obtain ⟨x,y,_,_,ax,xy,yb,l,r,_,_⟩ := RealWindow.edges d s n
    have xx := NamedWindowTransfer.from_late l ⟨ax,Spike.Stack.transV (weak xy) yb⟩
    have yy := NamedWindowTransfer.from_late r ⟨Spike.Stack.transV ax (weak xy),yb⟩
    obtain ⟨m,e⟩ := rational h g p ax xy yb j hj
    have G' := (IntrinsicNamedAddition.restrict g ax xy yb).1
    have H' := (IntrinsicNamedAddition.restrict h ax xy yb).1
    obtain ⟨i,f⟩ := MixedCriterion.law G'.2 (stage n) (positive n)
    obtain ⟨k,g⟩ := MixedCriterion.law H'.2 (stage n) (positive n)
    obtain ⟨u,lu⟩ := G'.1 ((i+k)+m)
    obtain ⟨v,lv⟩ := H'.1 ((i+k)+m)
    have iu := lower_cutoff (Nat.le_trans (Nat.le_add_right i k) (Nat.le_add_right _ m)) lu
    have kv := lower_cutoff (Nat.le_trans (Nat.le_add_left k i) (Nat.le_add_right _ m)) lv
    have mu := lower_cutoff (Nat.le_add_left m (i+k)) lu
    have mv := lower_cutoff (Nat.le_add_left m (i+k)) lv
    have au : Anchor (stage n) (ordinary G x y) u := ⟨i,fun z l=>⟨f z u l iu,f u z iu l⟩⟩
    have av : Anchor (stage n) (ordinary H x y) v := ⟨k,fun z l=>⟨g z v l kv,g v z kv l⟩⟩
    have u' : Late (completed a b X Y (ordinary G)) n u := ⟨n,Nat.le_refl _,x,y,xx,yy,xy,au⟩
    have v' : Late (completed a b X Y (ordinary H)) n v := ⟨n,Nat.le_refl _,x,y,xx,yy,xy,av⟩
    exact ⟨_,_,u',v',e _ _ mu mv⟩
  exact chain (NamedCompletedSeams.supply h eh sh s)
    (chain (NamedCompletedSeams.supply g eg sg s) (NamedCompletedSeams.agreement g eg sg s).1 q)
    (NamedCompletedSeams.agreement h eh sh s).2

#print axioms retag
#print axioms rational
#print axioms represented
end SignedTagComparison
