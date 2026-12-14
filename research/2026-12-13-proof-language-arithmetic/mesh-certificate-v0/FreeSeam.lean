import PiecewiseMesh
set_option autoImplicit false
namespace FreeSeam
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

-- Either ordinate is allowed exactly at the seam, assuming it exists.
def glue (b : Value) (G H : Graph) : Graph :=
  fun x v => (le x b ∧ G x v) ∨ (le b x ∧ H x v)

def Box (G : Graph) (a c l u : Value) :=
  ∀ x v, le a x → le x c → G x v → le l v ∧ le v u

def Block (G : Graph) (a c : Value) (k : Int) (x y v : Value) :=
  ∃ grid : Grid k x y, Read G a c grid v

theorem join (p : Block G a c k x y v) (q : Block G a c k y z w) :
    Block G a c k x z (add v w) := by
  obtain ⟨_,r⟩ := p
  obtain ⟨_,s⟩ := q
  exact ⟨_,.join r s⟩

-- Cut a reading at an arbitrary rational coordinate; do not retag.
theorem divide (hk : 0<k) (h : Block G a c k x z v) (xy : le x y) (yz : le y z) :
    ∃ l r, Block G a c k x y l ∧ Block G a c k y z r ∧
      le (add l r) v ∧ le v (add l r) := by
  obtain ⟨grid,h⟩ := h
  induction h with
  | @leaf x z t xz fine tag =>
    obtain ⟨w,aw,wc,f,near⟩ := tag
    have i : ¬Sep k x y := fun bad => fine (CutMesh.right hk yz bad)
    have j : ¬Sep k y z := fun bad => fine (CutMesh.left hk xy bad)
    have e := telescope x y z t
    exact ⟨_,_,⟨.leaf xy i,.leaf ⟨w,aw,wc,f,fun _ u v => near _ u (trans v yz)⟩⟩,
      ⟨.leaf yz j,.leaf ⟨w,aw,wc,f,fun _ u v => near _ (trans xy u) v⟩⟩,
      asle e,asle (show Same _ _ from e.symm)⟩
  | @join x m z f g i j p q left right =>
    by_cases e : y.v*m.d<m.v*y.d
    · obtain ⟨l,r,h,t,b,d⟩ := left xy (weak e)
      refine ⟨_,_,h,join t ⟨j,q⟩,?_,?_⟩ <;> rw [←assoc]
      · exact both b (refl _)
      exact both d (refl _)
    obtain ⟨l,r,h,t,b,d⟩ := right (order e) yz
    refine ⟨_,_,join ⟨i,p⟩ h,t,?_,?_⟩ <;> rw [assoc]
    · exact both (refl _) b
    exact both (refl _) d

-- Transfer when every graph witness in the block's 1/k neighborhood
-- can be reused. The prefix and suffix are not resampled.
theorem keep {a' c' : Value} (h : Block G a c k x y v)
    (p : ∀ t w, le a t → le t c → G t w → ∀ o, le x o → le o y → Near k o t →
      le a' t ∧ le t c' ∧ H t w) :
    Block H a' c' k x y v := by
  obtain ⟨_,h⟩ := h
  induction h with
  | @leaf x y t xy fine tag =>
    obtain ⟨w,aw,wc,f,near⟩ := tag
    obtain ⟨u,v,g⟩ := p w t aw wc f x (refl _) xy (near x (refl _) xy)
    exact ⟨.leaf xy fine,.leaf ⟨w,u,v,g,near⟩⟩
  | @join x m z f g i j _ _ left right =>
    exact join (left (fun t w a c h o e d => p t w a c h o e (trans d (ordered j))))
      (right (fun t w a c h o e d => p t w a c h o (trans (ordered i) e) d))

theorem bound (d : Box G a c l u) (h : Block G a c k x y v) :
    le (area x y l) v ∧ le v (area x y u) := by
  obtain ⟨grid,h⟩ := h
  have t : Trace (fun _ q => le l q ∧ le q u) x y v := by
    induction h with
    | @leaf _ _ _ xy _ tag =>
      obtain ⟨w,aw,wc,f,_⟩ := tag
      exact .leaf xy (fun _ _ _ => d w _ aw wc f)
    | join _ _ p q => exact .join p q
  exact ⟨compare (B:=fun _ q => q=l) (fun _ _ _ e f => e.symm ▸ f.1)
    (.leaf (ordered grid) (fun _ _ _ => rfl)) t,
    compare (C:=fun _ q => q=u) (fun _ _ _ e f => f.symm ▸ e.2) t
      (.leaf (ordered grid) (fun _ _ _ => rfl))⟩

#print axioms join
#print axioms divide
#print axioms keep
#print axioms bound

theorem embedL (bc : le b c) (h : Block G a b k x y v) :
    Block (glue b G H) a c k x y v :=
  keep h (fun _ _ a b g _ _ _ _ => ⟨a,trans b bc,.inl ⟨b,g⟩⟩)

theorem embedR (ab : le a b) (h : Block H b c k x y v) :
    Block (glue b G H) a c k x y v :=
  keep h (fun _ _ b c g _ _ _ _ => ⟨trans ab b,c,.inr ⟨b,g⟩⟩)

def Local (G : Graph) (a b c l u : Value) (m : Int) :=
  ∀ t v, le a t → le t c → G t v → Near m b t → le l v ∧ le v u

variable {m : Int}

theorem strip_bound (h : Block G a c k r s v) (d : Local G a b c l u m)
    (hm : 0<m) (f : 2*m≤k) (tight : ¬Sep (2*m) r s) (rb : le r b) (bs : le b s) :
    le (area r s l) v ∧ le v (area r s u) := by
  let B : Graph := fun _ w => le l w ∧ le w u
  apply bound (G:=B) (a:=a) (c:=c) (k:=k) (fun _ _ _ _ e => e)
  apply keep h
  intro t w at' tc g o ro os n
  have hi := mulPos (positive 1) hm
  have up {x y : Value} (e : Sep (2*m) x y) : Sep k x y :=
    tri e (rightScale ((gap _ _).mp (RelationalTail.pos hi e)) f)
  refine ⟨at',tc,d t w at' tc g ⟨?_,?_⟩⟩
  · intro e
    exact tight (CutMesh.left hi rb (CutMesh.right hi os
      ((RelationalTail.split e o).resolve_right (fun bad => n.1 (up bad)))))
  intro e
  exact tight (CutMesh.left hi ro (CutMesh.right hi bs
    ((RelationalTail.split e o).resolve_left (fun bad => n.2 (up bad)))))

-- Cut at the two edges of a narrow strip, keep the two exterior readings
-- exactly, and refill only the strip. Works with arbitrarily many leaves
-- in that strip and with near-tags, including zero-width cells.
theorem retag (ab : lt a b) (bc : lt b c) (d : Dense G a b) (e : Dense H b c)
    (w : Local (glue b G H) a b c l u m)
    (hm : 0<m) (hj : 0<j) (ik : a.d*b.d≤k) (jk : b.d*c.d≤k)
    (f : 2*m≤k) (t0 : 2*(2*m)<k) (g : 2*(j*delta u l)<k)
    (h : Block (glue b G H) a c k a c v) :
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
    rcases g with ⟨xb,g⟩|⟨bx,_⟩
    · exact ⟨ax,xb,g⟩
    exact False.elim (n.1 (CutMesh.left hk or' (CutMesh.right hk bx i)))
  have C : Block H b c k s c z' := by
    apply keep N
    intro x w ax xc g o so oc n
    rcases g with ⟨xb,_⟩|⟨bx,g⟩
    · exact False.elim (n.2 (CutMesh.left hk xb (CutMesh.right hk so t)))
    exact ⟨bx,xc,g⟩
  obtain ⟨p⟩ := StepMesh.supply (weak rb) k
  obtain ⟨q⟩ := StepMesh.supply (weak bs) k
  obtain ⟨a',P⟩ := readable d hk ar (refl _) p
  obtain ⟨c',Q⟩ := readable e hk (refl _) sc q
  have B : Block G a b k r b a' := ⟨_,P⟩
  have D : Block H b c k b s c' := ⟨_,Q⟩
  have W : Block (glue b G H) a c k r s (add a' c') :=
    join (embedL (weak bc) B) (embedR (weak ab) D)
  refine ⟨_,_,join A B,join D C,?_⟩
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

#print axioms embedL
#print axioms embedR
#print axioms strip_bound
#print axioms retag
end FreeSeam
