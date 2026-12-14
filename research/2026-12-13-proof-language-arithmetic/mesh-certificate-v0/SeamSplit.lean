import IntrinsicSeam
set_option autoImplicit false
namespace SeamSplit
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open CutAudit (lt Core)
open EndpointMotion (add)
open IntrinsicGauge (Assignment Gauge Cover Sum Low High cross)
open GaugeComparison (Ordered)
open GaugeBar (Bar)
open CutHost (Point name name_exact total)
open RelationalTail (Supply Cauchy Lower Upper)
variable {a b c d x y z p q r l u : Value} {i j k : Int} {D E F : Assignment} {A B : Gauge}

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

variable {L U : Value → Prop}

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



def Side (a b c : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt c y → U y) →
    U b ∨ L b ∨ (¬L b ∧ ¬U b)

-- Only supplied Cauchy assignments at the seam itself must agree.
def Compatible (D : Assignment) (b : Value) :=
  ∀ L U, Core L U → ¬L b → ¬U b → ∀ Y Z,
    D L U Y → D L U Z → Supply Y → Supply Z → Cauchy Y → Cauchy Z → NamedGraph.Agree Y Z

theorem compatible (ab : le a b) (o : Ordered D D a b) : Compatible D b := by
  intro L U c lb ub Y Z dy dz sy sz cy cz
  have i : ∀ x, lt x b → L x := fun x h => (c.locate _ _ h).resolve_right ub
  have r : ∀ x, lt b x → U x := fun x h => (c.locate _ _ h).resolve_left lb
  have g := o L U c (fun _ h => i _ (tt h ab)) r
  exact ⟨g Y Z dy dz sy sz cy cz,g Z Y dz dy sz sy cz cy⟩

def Patch (A : Gauge) (L U : Value → Prop) (p q l u : Value) :=
  ∃ r s v w, A L U r s v w ∧ le r p ∧ le q s ∧ le v l ∧ le u w

def joined (D : Assignment) (A B : Gauge) (b : Value) : Gauge :=
  fun L U p q l u => (L p ∧ U q ∧
    ∃ Y, D L U Y ∧ Supply Y ∧ Cauchy Y ∧ Lower Y l ∧ Upper Y u) ∧
    (lt p b → ¬L b ∧ Patch A L U p q l u) ∧ (lt b q → ¬U b ∧ Patch B L U p q l u)

private theorem smaller (p q : Value) : ∃ r, le r p ∧ le r q ∧ (r=p ∨ r=q) := by
  by_cases e : p.v*q.d<q.v*p.d
  · exact ⟨p,refl _,weak e,.inl rfl⟩
  exact ⟨q,order e,refl _,.inr rfl⟩

private theorem bigger (p q : Value) : ∃ r, le p r ∧ le q r ∧ (r=p ∨ r=q) := by
  by_cases e : p.v*q.d<q.v*p.d
  · exact ⟨q,weak e,refl _,.inr rfl⟩
  exact ⟨p,refl _,order e,.inl rfl⟩

theorem cover (s : Cover D a b A) (t : Cover D b c B)
    (o : Compatible D b) (side : Side a b c) : Cover D a c (joined D A B b) := by
  refine ⟨?_,fun _ _ _ _ _ _ h => h.1⟩
  intro L U d lo hi
  have left (n : ¬L b) := s.1 L U d lo (fun _ e => (d.locate _ _ e).resolve_left n)
  have right (n : ¬U b) := t.1 L U d (fun _ e => (d.locate _ _ e).resolve_right n) hi
  rcases side L U d lo hi with u|l|⟨lb,ub⟩
  · obtain ⟨p,q,l,v,f,lp,uq,y⟩ := left (fun h => d.apart b h u)
    obtain ⟨r,rq,rb,e⟩ := smaller q b
    have ur : U r := e.elim (fun h => h.symm ▸ uq) (fun h => h.symm ▸ u)
    exact ⟨p,r,l,v,⟨⟨lp,ur,y⟩,(fun _ => ⟨(fun e => d.apart _ e u),p,q,l,v,f,refl _,rq,refl _,refl _⟩),
      (fun bad => False.elim (noLt rb bad))⟩,lp,ur,y⟩
  · obtain ⟨p,q,w,v,f,lp,uq,y⟩ := right (d.apart b l)
    obtain ⟨r,pr,br,e⟩ := bigger p b
    have lr : L r := e.elim (fun h => h.symm ▸ lp) (fun h => h.symm ▸ l)
    exact ⟨r,q,w,v,⟨⟨lr,uq,y⟩,(fun bad => False.elim (noLt br bad)),
      (fun _ => ⟨d.apart _ l,p,q,w,v,f,pr,refl _,refl _,refl _⟩)⟩,lr,uq,y⟩
  obtain ⟨p,q,l,u,f,lp,uq,Y,dy,sy,cy,yl,yu⟩ := left lb
  obtain ⟨r,w,v,z,g,lr,uw,Z,dz,sz,cz,zv,zz⟩ := right ub
  have e := FixedSorted.both sy sz (o L U d lb ub Y Z dy dz sy sz cy cz)
  obtain ⟨m,pm,rm,h⟩ := bigger p r
  obtain ⟨n,nq,nw,i⟩ := smaller q w
  obtain ⟨a',la,va,j'⟩ := bigger l v
  obtain ⟨b',bu,bz,k'⟩ := smaller u z
  have lm : L m := h.elim (fun h => h.symm ▸ lp) (fun h => h.symm ▸ lr)
  have un : U n := i.elim (fun h => h.symm ▸ uq) (fun h => h.symm ▸ uw)
  have low : Lower Y a' := j'.elim (fun h => h.symm ▸ yl) (fun h => h.symm ▸ (e v).1.mpr zv)
  have high : Upper Y b' := k'.elim (fun h => h.symm ▸ yu) (fun h => h.symm ▸ (e z).2.mpr zz)
  exact ⟨m,n,a',b',⟨⟨lm,un,Y,dy,sy,cy,low,high⟩,
    (fun _ => ⟨lb,_,_,_,_,f,pm,nq,la,bu⟩),(fun _ => ⟨ub,_,_,_,_,g,rm,nw,va,bz⟩)⟩,
    lm,un,Y,dy,sy,cy,low,high⟩

#print axioms compatible
#print axioms cover

def Match (A : Gauge) (a b : Value) (i : Int) (x y l u : Value) :=
  ∃ v w, Sum A a b i x y v w ∧ le v l ∧ le u w

def Split (A B : Gauge) (a b c : Value) (i j : Int) (x y l u : Value) :=
  ∃ m n v w, Sum A a b i x b m n ∧ Sum B b c j b y v w ∧
    le (add m v) l ∧ le u (add n w)

def Walk (A B : Gauge) (a b c : Value) (i j : Int) (x y l u : Value) :=
  le x y ∧
  (le y b → Match A a b i x y l u) ∧
  (le b x → Match B b c j x y l u) ∧
  (le x b → le b y → Split A B a b c i j x y l u)

private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h];exact refl _

theorem cell (hi : 0<i) (hj : 0<j)
    (ax : le a x) (xy : le x y) (yc : le y c) (m : ¬Sep (i+j) x y)
    (d : Core L U) (lo : ∀ t, lt t a → L t) (up : ∀ t, lt c t → U t)
    (h : joined D A B b L U p q l u)
    (px : lt p x) (yq : lt y q) (nx : ¬U x) (ny : ¬L y) :
    Walk A B a b c i j x y (area x y l) (area x y u) := by
  have f : i≤i+j := by
    have g := orderJoin (refl i) (weak hj)
    rw [Int.add_zero] at g
    exact g
  have g : j≤i+j := by
    have t := orderJoin (weak hi) (refl j)
    rw [comm 0,Int.add_zero] at t
    exact t
  have small {k : Int} (hk : 0<k) (e : k≤i+j) : ¬Sep k x y :=
    fun bad => m (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hk bad)) e))
  have left (r : Value) (xr : le x r) (ry : le r y) (rb : le r b) (nr : ¬L r) :
      Match A a b i x r (area x r l) (area x r u) := by
    obtain ⟨_,p',q',v,w,t,hp,hq,hv,hw⟩ := h.2.1 (tt px (trans xr rb))
    exact ⟨_,_,.leaf ax xr rb (fun bad => small hi f (CutMesh.right hi ry bad)) d lo
      (fun z e => (d.locate _ _ (tl rb e)).resolve_left nr) t (tl hp px) (tt (tl ry yq) hq) nx nr,
      scaleLe xr hv,scaleLe xr hw⟩
  have right (r : Value) (xr : le x r) (ry : le r y) (br : le b r) (nr : ¬U r) :
      Match B b c j r y (area r y l) (area r y u) := by
    obtain ⟨_,p',q',v,w,t,hp,hq,hv,hw⟩ := h.2.2 (tl (trans br ry) yq)
    exact ⟨_,_,.leaf br ry yc (fun bad => small hj g (CutMesh.left hj xr bad)) d
      (fun z e => (d.locate _ _ (tt e br)).resolve_right nr) up t (tl hp (tt px xr)) (tt yq hq) nr ny,
      scaleLe ry hv,scaleLe ry hw⟩
  refine ⟨xy,fun e => left y xy (refl _) e ny,fun e => right x (refl _) xy e nx,?_⟩
  intro xb by'
  have lb := (h.2.1 (tt px xb)).1
  have ub := (h.2.2 (tl by' yq)).1
  obtain ⟨_,_,v,m1,m2⟩ := left b xb by' (refl _) lb
  obtain ⟨_,_,w,n1,n2⟩ := right b xb by' (refl _) ub
  exact ⟨_,_,_,_,v,w,trans (both m1 n1) (asle (GaugeLedger.telescope x b y l)),
    trans (asle (show Same _ _ from (GaugeLedger.telescope x b y u).symm)) (both m2 n2)⟩

#print axioms cell

private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

variable {v w : Value}
private theorem merge (h : Match A a b i x y l u) (g : Match A a b i y z v w) :
    Match A a b i x z (add l v) (add u w) := by
  obtain ⟨_,_,e,r,s⟩ := h
  obtain ⟨_,_,f,t,m⟩ := g
  exact ⟨_,_,.join e f,both r t,both s m⟩

theorem combine (h : Walk A B a b c i j x y l u) (g : Walk A B a b c i j y z v w) :
    Walk A B a b c i j x z (add l v) (add u w) := by
  obtain ⟨xy,f,g',t⟩ := h
  obtain ⟨yz,r,s,q⟩ := g
  refine ⟨trans xy yz,fun zb => merge (f (trans yz zb)) (r zb),
    fun bx => merge (g' bx) (s (trans bx xy)),?_⟩
  intro xb bz
  by_cases e : b.v*y.d<y.v*b.d
  · obtain ⟨_,_,_,_,p1,p2,l1,u1⟩ := t xb (weak e)
    obtain ⟨_,_,p3,l2,u2⟩ := s (weak e)
    refine ⟨_,_,_,_,p1,.join p2 p3,?_,?_⟩
    · rw [←assoc];exact both l1 l2
    rw [←assoc];exact both u1 u2
  obtain ⟨_,_,p1,l1,u1⟩ := f (order e)
  obtain ⟨_,_,_,_,p2,p3,l2,u2⟩ := q (order e) bz
  refine ⟨_,_,_,_,.join p1 p2,p3,?_,?_⟩
  · rw [assoc];exact both l1 l2
  rw [assoc];exact both u1 u2

theorem divide (hi : 0<i) (hj : 0<j) (d : Sum (joined D A B b) a c (i+j) x y l u) :
    Walk A B a b c i j x y l u := by
  induction d with
  | leaf ax xy yc n d lo up h px yq nx ny => exact cell hi hj ax xy yc n d lo up h px yq nx ny
  | join _ _ left right => exact combine left right

#print axioms combine
#print axioms divide

theorem low (ab : le a b) (bc : le b c) (o : Compatible D b) (d : Side a b c)
    (s : IntrinsicSeam.LowerSum D D a b c p) : Low D a c p := by
  obtain ⟨q,r,⟨l,e,A,i,hi,f,g⟩,⟨u,t,B,j,hj,v,w⟩,h⟩ := s
  have pos : 0<i+j := by
    have a := orderJoin hi (weak hj)
    rw [Int.add_zero] at a
    exact a
  refine ⟨_,h,_,i+j,pos,cover f v o d,?_⟩
  intro x y z
  obtain ⟨_,_,_,_,left,right,a',_⟩ := (divide hi hj z).2.2.2 ab bc
  exact trans (both (trans (weak e) (g _ _ left)) (trans (weak t) (w _ _ right))) a'

theorem high (ab : le a b) (bc : le b c) (o : Compatible D b) (d : Side a b c)
    (s : IntrinsicSeam.UpperSum D D a b c p) : High D a c p := by
  obtain ⟨q,r,⟨l,e,A,i,hi,f,g⟩,⟨u,t,B,j,hj,v,w⟩,h⟩ := s
  have pos : 0<i+j := by
    have a := orderJoin hi (weak hj)
    rw [Int.add_zero] at a
    exact a
  refine ⟨_,h,_,i+j,pos,cover f v o d,?_⟩
  intro x y z
  obtain ⟨_,_,_,_,left,right,_,a'⟩ := (divide hi hj z).2.2.2 ab bc
  exact trans a' (both (trans (g _ _ left) (weak e)) (trans (w _ _ right) (weak t)))

theorem located (ab : le a b) (bc : le b c) (o : Compatible D b) (d : Side a b c)
    (s : IntrinsicSeam.Exists D a b) (t : IntrinsicSeam.Exists D b c) :
    ∀ p q, lt p q → Low D a c p ∨ High D a c q :=
  fun p q h => ((IntrinsicSeam.sum_core s t).locate p q h).imp (low ab bc o d) (high ab bc o d)

#print axioms low
#print axioms high
#print axioms located

theorem additive (ab : le a b) (bc : le b c) (i : Bar a b) (j : Bar b c)
    (e : Ordered D D a b) (f : Ordered D D b c) (d : Side a b c)
    (s : IntrinsicSeam.Exists D a b) (t : IntrinsicSeam.Exists D b c) :
    ∀ p, (Low D a c p ↔ ∃ q r, Low D a b q ∧ Low D b c r ∧ lt p (add q r)) ∧
      (High D a c p ↔ ∃ q r, High D a b q ∧ High D b c r ∧ lt (add q r) p) :=
  (IntrinsicSeam.criterion ab bc i j e f s t).mp (located ab bc (compatible ab e) d s t)

#print axioms additive
end SeamSplit
