import SeamSplit
import IntrinsicSlope
set_option autoImplicit false
namespace NeutralSeam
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



open SeamSplit (Match Split)
variable {s v w m n f g h t : Value}
private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h];exact refl _

private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _


def Active (A : Gauge) (a b r v w : Value) (i : Int) (x l u : Value) :=
  ∃ z m n, le r z ∧ le z b ∧ Sum A a b i a z m n ∧
    le (add m (area z x v)) l ∧ le u (add n (area z x w))

def Run (A B : Gauge) (a b c r s v w : Value) (i j : Int) (x l u : Value) :=
  (lt x r → Match A a b i a x l u) ∧
  (le r x → le x s → Active A a b r v w i x l u) ∧
  (lt s x → Split A B a b c i j a x l u)

def Cell (A B : Gauge) (a b c r s v w : Value) (i j : Int) (x y l u : Value) :=
  le x y ∧ (lt x r → le y b ∧ Match A a b i x y l u) ∧
  (lt s y → le b x ∧ Match B b c j x y l u) ∧
  (le r x → le y s → le (area x y v) l ∧ le u (area x y w))

def Seal (A B : Gauge) (a b c r s v w : Value) (i j : Int) :=
  (∀ z, le r z → le z b → Match A a b i z b (area z b v) (area z b w)) ∧
  (∀ z, le b z → le z s → Match B b c j b z (area b z v) (area b z w))

private theorem plus0 (x y : Value) (z : y.v=0) : Same (add x y) x := by
  unfold Same
  dsimp only [add, AdjacentSplice.plus]
  rw [z,zeroTimes,Int.add_zero,slide,timesComm y.d]

private theorem zarea (x y : Value) : (area x x y).v=0 := by
  dsimp only [area,delta]
  rw [diag,zeroTimes]

private theorem merge (h : Match A a b i x y l u) (g : Match A a b i y z v w) :
    Match A a b i x z (add l v) (add u w) := by
  obtain ⟨_,_,e,r,s⟩ := h
  obtain ⟨_,_,f,t,m⟩ := g
  exact ⟨_,_,.join e f,both r t,both s m⟩


theorem advance (rb : lt r b) (cap : Seal A B a b c r s v w i j)
    (prev : Run A B a b c r s v w i j x m n)
    (e : Cell A B a b c r s v w i j x y l u) :
    Run A B a b c r s v w i j y (add m l) (add n u) := by
  refine ⟨fun yr => merge (prev.1 (tl e.1 yr)) (e.2.1 (tl e.1 yr)).2,?_,?_⟩
  · intro ry ys
    by_cases xr : x.v*r.d<r.v*x.d
    · obtain ⟨yb,hx⟩ := e.2.1 xr
      obtain ⟨h,k,p1,p2,p3⟩ := merge (prev.1 xr) hx
      exact ⟨y,h,k,ry,yb,p1,trans (asle (plus0 h _ (zarea y v))) p2,
        trans p3 (asle (show Same _ _ from (plus0 k _ (zarea y w)).symm))⟩
    obtain ⟨z,h,k,h1,h2,d,h3,h4⟩ := prev.2.1 (order xr) (trans e.1 ys)
    obtain ⟨t1,t2⟩ := e.2.2.2 (order xr) ys
    refine ⟨z,h,k,h1,h2,d,?_,?_⟩
    · apply trans _ (both h3 t1)
      rw [assoc]
      exact monotone h (asle (show Same _ _ from (GaugeLedger.telescope z x y v).symm))
    apply trans (both h4 t2)
    rw [assoc]
    exact monotone k (asle (GaugeLedger.telescope z x y w))
  intro sy
  obtain ⟨bx,f,g,d,q,s'⟩ := e.2.2.1 sy
  have done : Split A B a b c i j a x m n := by
    by_cases sx : s.v*x.d<x.v*s.d
    · exact prev.2.2 sx
    obtain ⟨z,h,k,h1,h2,f',h3,h4⟩ := prev.2.1 (trans (weak rb) bx) (order sx)
    obtain ⟨_,_,d1,e1,e2⟩ := cap.1 z h1 h2
    obtain ⟨_,_,d2,e3,e4⟩ := cap.2 x bx (order sx)
    refine ⟨_,_,_,_,.join f' d1,d2,?_,?_⟩
    · rw [assoc]
      exact trans (monotone h (trans (both e1 e3) (asle (GaugeLedger.telescope z b x v)))) h3
    rw [assoc]
    exact trans h4 (monotone k (trans (asle (show Same _ _ from (GaugeLedger.telescope z b x w).symm)) (both e2 e4)))
  obtain ⟨_,_,_,_,d1,d2,l1,u1⟩ := done
  refine ⟨_,_,_,_,d1,.join d2 d,?_,?_⟩
  · rw [←assoc];exact both l1 q
  rw [←assoc];exact both u1 s'

#print axioms advance
private theorem smaller (p q : Value) : ∃ r, le r p ∧ le r q ∧ (r=p ∨ r=q) := by
  by_cases e : p.v*q.d<q.v*p.d
  · exact ⟨p,refl _,weak e,.inl rfl⟩
  exact ⟨q,order e,refl _,.inr rfl⟩

private theorem bigger (p q : Value) : ∃ r, le p r ∧ le q r ∧ (r=p ∨ r=q) := by
  by_cases e : p.v*q.d<q.v*p.d
  · exact ⟨q,weak e,refl _,.inr rfl⟩
  exact ⟨p,refl _,order e,.inl rfl⟩


def Mark (D : Assignment) (L U : Value → Prop) (v w : Value) :=
  ∃ Y, D L U Y ∧ Supply Y ∧ Cauchy Y ∧ Lower Y v ∧ Upper Y w

private theorem intersect (o : Ordered D D a b) (d : Core L U)
    (lo : ∀ t, lt t a → L t) (hi : ∀ t, lt b t → U t)
    (h : Mark D L U l u) (g : Mark D L U v w) :
    ∃ m n, Mark D L U m n ∧ le l m ∧ le n u ∧ le v m ∧ le n w := by
  obtain ⟨Y,dy,sy,cy,yl,yu⟩ := h
  obtain ⟨Z,dz,sz,cz,zv,zw⟩ := g
  have f := o L U d lo hi
  have e := FixedSorted.both sy sz ⟨f Y Z dy dz sy sz cy cz,f Z Y dz dy sz sy cz cy⟩
  obtain ⟨m,lm,vm,h⟩ := bigger l v
  obtain ⟨n,nu,nw,g⟩ := smaller u w
  have low : Lower Y m := h.elim (fun h => h.symm ▸ yl) (fun h => h.symm ▸ (e v).1.mpr zv)
  have high : Upper Y n := g.elim (fun h => h.symm ▸ yu) (fun h => h.symm ▸ (e w).2.mpr zw)
  exact ⟨m,n,⟨Y,dy,sy,cy,low,high⟩,lm,nu,vm,nw⟩

def neutral (D : Assignment) (A B : Gauge) (a b c r s v w : Value) (i j : Int) : Gauge :=
  fun L U p q l u => (L p ∧ U q ∧ Mark D L U l u) ∧
    ∀ x y, le a x → le x y → le y c → ¬Sep (i+j) x y → lt p x → lt y q → ¬U x → ¬L y →
      Cell A B a b c r s v w i j x y (area x y l) (area x y u)

private theorem short (h : 0<i) (g : 0<j) (m : ¬Sep (i+j) x y) : ¬Sep i x y := by
  have f := orderJoin (refl i) (weak g)
  rw [Int.add_zero] at f
  exact fun bad => m (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos h bad)) f))

theorem cover (hi : 0<i) (hj : 0<j) (pr : lt p r) (rb : lt r b) (bs : lt b s) (sq : lt s q)
    (o : Ordered D D a b) (t : Ordered D D b c)
    (e : Cover D a b A) (g : Cover D b c B)
    (near : ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt c y → U y) →
      L p → U q → Mark D L U v w) :
    Cover D a c (neutral D A B a b c r s v w i j) := by
  refine ⟨?_,fun _ _ _ _ _ _ h => h.1⟩
  intro L U d lo up
  let Goal := ∃ f h l u, neutral D A B a b c r s v w i j L U f h l u ∧ L f ∧ U h ∧ Mark D L U l u
  have left (ub : U b) : Goal := by
    have up' : ∀ z, lt b z → U z := fun _ h => CutAudit.up d (weak h) ub
    obtain ⟨f,h,l,u,patch,lf,uh,mark⟩ := e.1 L U d lo up'
    have ready : ∃ z m n, U z ∧ le z b ∧ le z h ∧ Mark D L U m n ∧ le l m ∧ le n u ∧
        (le z r ∨ (le v m ∧ le n w)) := by
      rcases d.locate p r pr with lp|ur
      · obtain ⟨m,n,q',m1,m2,m3,m4⟩ := intersect o d lo up' mark (near L U d lo up lp (up' _ (tt bs (weak sq))))
        obtain ⟨z,zb,zh,hz⟩ := smaller b h
        exact ⟨z,m,n,hz.elim (fun e => e.symm ▸ ub) (fun e => e.symm ▸ uh),zb,zh,q',m1,m2,.inr ⟨m3,m4⟩⟩
      obtain ⟨z,zr,zh,hz⟩ := smaller r h
      exact ⟨z,l,u,hz.elim (fun e => e.symm ▸ ur) (fun e => e.symm ▸ uh),trans zr (weak rb),zh,
        mark,refl _,refl _,.inl zr⟩
    obtain ⟨z,m,n,uz,zb,zh,tag,lm,nu,bound⟩ := ready
    refine ⟨f,z,m,n,⟨⟨lf,uz,tag⟩,?_⟩,lf,uz,tag⟩
    intro x y ax xy _ narrow fx yz nx ny
    have yb := tt yz zb
    refine ⟨xy,fun _ => ⟨weak yb,_,_,.leaf ax xy (weak yb) (short hi hj narrow) d lo up' patch
      fx (tt yz zh) nx ny,scaleLe xy lm,scaleLe xy nu⟩,fun sy => False.elim (noLt (weak (tt yb (weak bs))) sy),?_⟩
    intro rx _
    have t := bound.resolve_left (fun zr => noLt (trans (trans zr rx) xy) yz)
    exact ⟨scaleLe xy t.1,scaleLe xy t.2⟩
  have right (lb : L b) : Goal := by
    have lo' : ∀ z, lt z b → L z := fun _ h => CutAudit.down d (weak h) lb
    obtain ⟨f,h,l,u,patch,lf,uh,mark⟩ := g.1 L U d lo' up
    have ready : ∃ z m n, L z ∧ le b z ∧ le f z ∧ Mark D L U m n ∧ le l m ∧ le n u ∧
        (le s z ∨ (le v m ∧ le n w)) := by
      rcases d.locate s q sq with ls|uq
      · obtain ⟨z,sz,fz,hz⟩ := bigger s f
        exact ⟨z,l,u,hz.elim (fun e => e.symm ▸ ls) (fun e => e.symm ▸ lf),trans (weak bs) sz,fz,
          mark,refl _,refl _,.inl sz⟩
      obtain ⟨m,n,q',m1,m2,m3,m4⟩ := intersect t d lo' up mark (near L U d lo up (lo' _ (tt pr (weak rb))) uq)
      obtain ⟨z,bz,fz,hz⟩ := bigger b f
      exact ⟨z,m,n,hz.elim (fun e => e.symm ▸ lb) (fun e => e.symm ▸ lf),bz,fz,q',m1,m2,.inr ⟨m3,m4⟩⟩
    obtain ⟨z,m,n,lz,bz,fz,tag,lm,nu,bound⟩ := ready
    refine ⟨z,h,m,n,⟨⟨lz,uh,tag⟩,?_⟩,lz,uh,tag⟩
    intro x y _ xy yc narrow zx yh nx ny
    have bx := tl bz zx
    rw [comm i j] at narrow
    refine ⟨xy,fun xr => False.elim (noLt (weak (tt rb (weak bx))) xr),
      fun _ => ⟨weak bx,_,_,.leaf (weak bx) xy yc (short hj hi narrow) d lo' up patch
        (tl fz zx) yh nx ny,scaleLe xy lm,scaleLe xy nu⟩,?_⟩
    intro _ ys
    have t := bound.resolve_left (fun sz => noLt (trans xy (trans ys sz)) zx)
    exact ⟨scaleLe xy t.1,scaleLe xy t.2⟩
  rcases d.locate r b rb with lr|ub
  · rcases d.locate b s bs with lb|us
    · exact right lb
    have mark := near L U d lo up (CutAudit.down d (weak pr) lr) (CutAudit.up d (weak sq) us)
    refine ⟨r,s,v,w,⟨⟨lr,us,mark⟩,?_⟩,lr,us,mark⟩
    intro x y _ xy _ _ rx ys _ _
    exact ⟨xy,fun xr => False.elim (noLt (weak rx) xr),fun sy => False.elim (noLt (weak ys) sy),
      fun _ _ => ⟨refl _,refl _⟩⟩
  exact left ub

#print axioms cover

theorem split (ar : lt a r) (rb : lt r b) (bs : lt b s) (sc : lt s c)
    (hi : 0<i) (fa : Cover D a b A) (cap : Seal A B a b c r s v w i j)
    (d : Sum (neutral D A B a b c r s v w i j) a c (i+j) a c l u) :
    Split A B a b c i j a c l u := by
  have run {x y f g : Value} (d' : Sum (neutral D A B a b c r s v w i j) a c (i+j) x y f g) :
      ∀ m n, Run A B a b c r s v w i j x m n → Run A B a b c r s v w i j y (add m f) (add n g) := by
    induction d' with
    | leaf ax xy yc narrow _ _ _ z px yq nx ny =>
      exact fun _ _ h => advance rb cap h (z.2 _ _ ax xy yc narrow px yq nx ny)
    | join _ _ lt' rt' =>
      intro m n h
      rw [←assoc,←assoc]
      exact rt' _ _ (lt' m n h)
  have ab := tt ar (weak rb)
  have ca := (CutHost.rat a).core
  have ha : ∀ x, lt b x → (CutHost.rat a).U x := fun _ p => tl (weak ab) p
  obtain ⟨f,g,h',k',w',lf,ug,_⟩ := fa.1 _ _ ca (fun _ h => h) ha
  let m := area a a h'
  let n := area a a k'
  have d0 : Sum A a b i a a m n := .leaf (refl _) (refl _) (weak ab)
    (fun bad => noLt (refl _) (RelationalTail.pos hi bad)) ca (fun _ h => h) ha w' lf ug
    (fun e => noLt (refl _) e) (fun e => noLt (refl _) e)
  have h : Run A B a b c r s v w i j a m n := by
    refine ⟨fun _ => ⟨_,_,d0,refl _,refl _⟩,
      fun ra => False.elim (noLt ra ar),fun sa => False.elim (noLt ?_ sa)⟩
    exact trans (weak ar) (trans (weak rb) (weak bs))
  obtain ⟨_,_,_,_,d1,d2,e1,e2⟩ := (run d m n h).2.2 sc
  have mz : m.v=0 := zarea a h'
  have nz : n.v=0 := zarea a k'
  rw [sym m l] at e1
  rw [sym n u] at e2
  exact ⟨_,_,_,_,d1,d2,trans e1 (asle (plus0 l m mz)),trans (asle (show Same _ _ from (plus0 u n nz).symm)) e2⟩

open CutHost (rat)
open RelationalTail (Family)
variable {Y : Family}

def AtSeam (D : Assignment) (a b c : Value) :=
  ∃ Y, D (rat b).L (rat b).U Y ∧ Supply Y ∧ Cauchy Y ∧
    IntrinsicSlope.Continuous D a c (name (rat b)) Y

theorem assemble (ab : lt a b) (bc : lt b c)
    (o : Ordered D D a b) (t : Ordered D D b c) (h : AtSeam D a b c)
    (hi : 0<i) (hj : 0<j) (e : Cover D a b A) (g : Cover D b c B) :
    ∃ H, Cover D a c H ∧ ∀ l u, Sum H a c (i+j) a c l u → Split A B a b c i j a c l u := by
  obtain ⟨Y,dy,sy,cy,ct⟩ := h
  have d := (rat b).core
  have lo : ∀ x, lt x a → (rat b).L x := fun _ h => tt h (weak ab)
  have up : ∀ x, lt c x → (rat b).U x := fun _ h => tl (weak bc) h
  obtain ⟨p1,q1,l1,u1,f1,lp1,uq1,m1⟩ := e.1 _ _ d lo (fun _ h => h)
  obtain ⟨p2,q2,l2,u2,f2,lp2,uq2,m2⟩ := g.1 _ _ d (fun _ h => h) up
  obtain ⟨v,w,⟨Z,dz,sz,cz,zv,zw⟩,a1,b1,a2,b2⟩ := intersect o d lo (fun _ h => h) m1 m2
  have ord := o _ _ d lo (fun _ h => h)
  have eq := FixedSorted.both sy sz ⟨ord Y Z dy dz sy sz cy cz,ord Z Y dz dy sz sy cz cy⟩
  obtain ⟨p,q,pb,bq,near⟩ := ct v w ((eq v).1.mpr zv) ((eq w).2.mpr zw)
  have ex := (name_exact (rat b)).2.2
  have rb' : lt p b := (ex p).1.mp pb
  have bs' : lt b q := (ex q).2.mp bq
  obtain ⟨x,y,xb,by',narrow⟩ := CutMesh.narrow d lp1 uq2
    (show 0<i+j from by have z := orderJoin hi (weak hj); rw [Int.add_zero] at z; exact z)
  have left {f g : Value} (u : lt f b) (v : lt g b) :
      ∃ z, lt f z ∧ lt g z ∧ lt z b := by
    obtain ⟨z,fz,gz,r⟩ := bigger f g
    have zb : lt z b := r.elim (fun e => e.symm ▸ u) (fun e => e.symm ▸ v)
    obtain ⟨w,zw,wb⟩ := d.left z zb
    exact ⟨w,tl fz zw,tl gz zw,wb⟩
  have right {f g : Value} (u : lt b f) (v : lt b g) :
      ∃ z, lt z f ∧ lt z g ∧ lt b z := by
    obtain ⟨z,zf,zg,r⟩ := smaller f g
    have bz : lt b z := r.elim (fun e => e.symm ▸ u) (fun e => e.symm ▸ v)
    obtain ⟨w,wz,bw⟩ := d.right z bz
    exact ⟨w,tt wz zf,tt wz zg,bw⟩
  obtain ⟨r0,ar0,pr0,h0⟩ := left ab rb'
  obtain ⟨r1,p1r1,xr1,h1⟩ := left lp1 xb
  obtain ⟨r,r0r,r1r,rb⟩ := left h0 h1
  obtain ⟨s0,s0c,s0q,h2⟩ := right bc bs'
  obtain ⟨s1,s1q2,s1y,h3⟩ := right uq2 by'
  obtain ⟨s,ss0,ss1,bs⟩ := right h2 h3
  have ar := tt ar0 (weak r0r)
  have sc := tt ss0 (weak s0c)
  refine ⟨_,cover hi hj (tt pr0 (weak r0r)) rb bs (tt ss0 (weak s0q)) o t e g near,?_⟩
  intro l u sum
  apply split ar rb bs sc hi e _ sum
  have nb : ¬ (rat b).L b := fun z => noLt (refl _) z
  have nu : ¬ (rat b).U b := fun z => noLt (refl _) z
  constructor
  · intro z rz zb
    have az := trans (weak ar) rz
    have small : ¬Sep i z b := fun bad => short hi hj narrow (CutMesh.left hi
      (trans (weak xr1) (trans (weak r1r) rz)) (CutMesh.right hi (weak by') bad))
    exact ⟨_,_,.leaf az zb (refl _) small d lo (fun _ h => h) f1 (tt p1r1 (trans (weak r1r) rz)) uq1
      (fun h => noLt zb h) nb,scaleLe zb a1,scaleLe zb b1⟩
  intro z bz zs
  have zc := trans zs (weak sc)
  rw [comm i j] at narrow
  have small : ¬Sep j b z := fun bad => short hj hi narrow (CutMesh.left hj
      (weak xb) (CutMesh.right hj (trans zs (trans (weak ss1) (weak s1y))) bad))
  exact ⟨_,_,.leaf (refl _) bz zc small d (fun _ h => h) up f2 lp2 (tl (trans zs (weak ss1)) s1q2)
      nu (fun h => noLt bz h),scaleLe bz a2,scaleLe bz b2⟩

#print axioms split
#print axioms assemble

theorem low (ab : lt a b) (bc : lt b c) (o : Ordered D D a b) (t' : Ordered D D b c) (d : AtSeam D a b c)
    (s : IntrinsicSeam.LowerSum D D a b c p) : Low D a c p := by
  obtain ⟨q,r,⟨l,e,A,i,hi,f,g⟩,⟨u,t,B,j,hj,v,w⟩,h⟩ := s
  have pos : 0<i+j := by
    have a := orderJoin hi (weak hj)
    rw [Int.add_zero] at a
    exact a
  obtain ⟨H,wh,accept⟩ := assemble ab bc o t' d hi hj f v
  refine ⟨_,h,H,i+j,pos,wh,?_⟩
  intro x y z
  obtain ⟨_,_,_,_,left,right,a',_⟩ := accept x y z
  exact trans (both (trans (weak e) (g _ _ left)) (trans (weak t) (w _ _ right))) a'

theorem high (ab : lt a b) (bc : lt b c) (o : Ordered D D a b) (t' : Ordered D D b c) (d : AtSeam D a b c)
    (s : IntrinsicSeam.UpperSum D D a b c p) : High D a c p := by
  obtain ⟨q,r,⟨l,e,A,i,hi,f,g⟩,⟨u,t,B,j,hj,v,w⟩,h⟩ := s
  have pos : 0<i+j := by
    have a := orderJoin hi (weak hj)
    rw [Int.add_zero] at a
    exact a
  obtain ⟨H,wh,accept⟩ := assemble ab bc o t' d hi hj f v
  refine ⟨_,h,H,i+j,pos,wh,?_⟩
  intro x y z
  obtain ⟨_,_,_,_,left,right,_,a'⟩ := accept x y z
  exact trans a' (both (trans (g _ _ left) (weak e)) (trans (w _ _ right) (weak t)))

theorem located (ab : lt a b) (bc : lt b c) (o : Ordered D D a b) (t' : Ordered D D b c) (d : AtSeam D a b c)
    (s : IntrinsicSeam.Exists D a b) (t : IntrinsicSeam.Exists D b c) :
    ∀ p q, lt p q → Low D a c p ∨ High D a c q :=
  fun p q h => ((IntrinsicSeam.sum_core s t).locate p q h).imp (low ab bc o t' d) (high ab bc o t' d)

#print axioms low
#print axioms high
#print axioms located

theorem additive (ab : lt a b) (bc : lt b c) (i : Bar a b) (j : Bar b c)
    (e : Ordered D D a b) (f : Ordered D D b c) (d : AtSeam D a b c)
    (s : IntrinsicSeam.Exists D a b) (t : IntrinsicSeam.Exists D b c) :
    ∀ p, (Low D a c p ↔ ∃ q r, Low D a b q ∧ Low D b c r ∧ lt p (add q r)) ∧
      (High D a c p ↔ ∃ q r, High D a b q ∧ High D b c r ∧ lt (add q r) p) :=
  (IntrinsicSeam.criterion (weak ab) (weak bc) i j e f s t).mp (located ab bc e f d s t)

#print axioms additive
end NeutralSeam

