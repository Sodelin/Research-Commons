import NeutralSeam
set_option autoImplicit false
namespace BoundedSeam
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

open SeamSplit (Match)
open NeutralSeam (Active Cell Mark neutral cover)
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

private theorem joinNear (e : ¬Sep (2*k) x y) (f : ¬Sep (2*k) v w) :
    ¬Sep k (add x v) (add y w) := by
  intro h
  rcases RelationalTail.split h (add y v) with z|z
  · exact e ((shiftSep _ _ _ _).mp z)
  rw [sym y v,sym y w] at z
  exact f ((shiftSep _ _ _ _).mp z)

def Split (A B : Gauge) (a b c : Value) (i j k : Int) (x y l u : Value) :=
  ∃ m n v w, Sum A a b i x b m n ∧ Sum B b c j b y v w ∧
    (¬Sep k l (add m v)) ∧ (¬Sep k (add n w) u)

def Run (A B : Gauge) (a b c r s v w : Value) (i j k : Int) (x l u : Value) :=
  (lt x r → Match A a b i a x l u) ∧
  (le r x → le x s → Active A a b r v w i x l u) ∧
  (lt s x → Split A B a b c i j k a x l u)


def Seal (A B : Gauge) (a b c r s v w : Value) (i j k : Int) :=
  (∀ z, le r z → le z b → ∃ l u, Sum A a b i z b l u ∧
    (¬Sep (2*k) (area z b v) l) ∧ (¬Sep (2*k) u (area z b w))) ∧
  (∀ z, le b z → le z s → ∃ l u, Sum B b c j b z l u ∧
    (¬Sep (2*k) (area b z v) l) ∧ (¬Sep (2*k) u (area b z w)))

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


theorem advance (hk : 0<k) (rb : lt r b) (cap : Seal A B a b c r s v w i j k)
    (prev : Run A B a b c r s v w i j k x m n)
    (e : Cell A B a b c r s v w i j x y l u) :
    Run A B a b c r s v w i j k y (add m l) (add n u) := by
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
  have done : Split A B a b c i j k a x m n := by
    by_cases sx : s.v*x.d<x.v*s.d
    · exact prev.2.2 sx
    obtain ⟨z,h,k,h1,h2,f',h3,h4⟩ := prev.2.1 (trans (weak rb) bx) (order sx)
    obtain ⟨_,_,d1,e1,e2⟩ := cap.1 z h1 h2
    obtain ⟨_,_,d2,e3,e4⟩ := cap.2 x bx (order sx)
    refine ⟨_,_,_,_,.join f' d1,d2,?_,?_⟩
    · rw [assoc]
      intro bad
      have a := CutMesh.left hk h3 bad
      rw [sym h,sym h] at a
      exact joinNear e1 e3 (CutMesh.left hk (asle (GaugeLedger.telescope z b x v)) ((shiftSep _ _ _ _).mp a))
    rw [assoc]
    intro bad
    have a := CutMesh.right hk h4 bad
    rw [sym k,sym k] at a
    exact joinNear e2 e4 (CutMesh.right hk (asle (show Same _ _ from (GaugeLedger.telescope z b x w).symm))
      ((shiftSep _ _ _ _).mp a))
  obtain ⟨_,_,_,_,d1,d2,l1,u1⟩ := done
  refine ⟨_,_,_,_,d1,.join d2 d,?_,?_⟩
  · rw [←assoc]
    exact fun bad => l1 ((shiftSep _ _ _ _).mp (CutMesh.left hk (monotone m q) bad))
  rw [←assoc]
  exact fun bad => u1 ((shiftSep _ _ _ _).mp (CutMesh.right hk (monotone n s') bad))

#print axioms advance
theorem smaller (p q : Value) : ∃ r, le r p ∧ le r q ∧ (r=p ∨ r=q) := by
  by_cases e : p.v*q.d<q.v*p.d
  · exact ⟨p,refl _,weak e,.inl rfl⟩
  exact ⟨q,order e,refl _,.inr rfl⟩

private theorem bigger (p q : Value) : ∃ r, le p r ∧ le q r ∧ (r=p ∨ r=q) := by
  by_cases e : p.v*q.d<q.v*p.d
  · exact ⟨q,weak e,refl _,.inr rfl⟩
  exact ⟨p,refl _,order e,.inl rfl⟩


private theorem short (h : 0<i) (g : 0<j) (m : ¬Sep (i+j) x y) : ¬Sep i x y := by
  have f := orderJoin (refl i) (weak g)
  rw [Int.add_zero] at f
  exact fun bad => m (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos h bad)) f))

theorem split (hk : 0<k) (ar : lt a r) (rb : lt r b) (bs : lt b s) (sc : lt s c)
    (hi : 0<i) (fa : Cover D a b A) (cap : Seal A B a b c r s v w i j k)
    (d : Sum (neutral D A B a b c r s v w i j) a c (i+j) a c l u) :
    Split A B a b c i j k a c l u := by
  have run {x y f g : Value} (d' : Sum (neutral D A B a b c r s v w i j) a c (i+j) x y f g) :
      ∀ m n, Run A B a b c r s v w i j k x m n → Run A B a b c r s v w i j k y (add m f) (add n g) := by
    induction d' with
    | leaf ax xy yc narrow _ _ _ z px yq nx ny =>
      exact fun _ _ h => advance hk rb cap h (z.2 _ _ ax xy yc narrow px yq nx ny)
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
  have h : Run A B a b c r s v w i j k a m n := by
    refine ⟨fun _ => ⟨_,_,d0,refl _,refl _⟩,
      fun ra => False.elim (noLt ra ar),fun sa => False.elim (noLt ?_ sa)⟩
    exact trans (weak ar) (trans (weak rb) (weak bs))
  obtain ⟨_,_,_,_,d1,d2,e1,e2⟩ := (run d m n h).2.2 sc
  have mz : m.v=0 := zarea a h'
  have nz : n.v=0 := zarea a k'
  rw [sym m l] at e1
  rw [sym n u] at e2
  exact ⟨_,_,_,_,d1,d2,(fun bad => e1 (CutMesh.left hk (asle (plus0 l m mz)) bad)),
    (fun bad => e2 (CutMesh.right hk (asle (show Same _ _ from (plus0 u n nz).symm)) bad))⟩

#print axioms split

theorem contract (h : Sep k (area a b p) (area a b q)) : Sep (k*delta q p) a b := by
  have r := mulPos b.pos a.pos
  have w := rightScale r (show 1≤p.d*q.d from mulPos p.pos q.pos)
  rw [Int.one_mul,timesComm b.d a.d] at w
  apply tri w
  apply unscale r
  dsimp only [RelationalTail.Sep,area,delta] at h ⊢
  simp only [timesSub,subTimes,slide,timesComm,switch] at h ⊢
  exact h

theorem small (u : le x y) (m : ¬Sep i x y) (e : k*delta q p ≤ i) :
    ¬Sep k (area x y p) (area x y q) := by
  intro bad
  have g := contract bad
  apply m
  by_cases v : x.v*y.d<y.v*x.d
  · exact tri g (rightScale ((gap _ _).mp v) e)
  have z := anti u (order v)
  dsimp only [RelationalTail.Sep] at g ⊢
  rw [z,diag] at g ⊢
  rw [timesComm _ 0,zeroTimes] at g ⊢
  exact g

private theorem grow (x y : Int) : ∃ z, x≤z ∧ y≤z := by
  by_cases h : x<y
  · exact ⟨y,weak h,refl _⟩
  exact ⟨x,refl _,order h⟩
#print axioms contract
#print axioms small

open CutHost (rat)

-- A single local, bounded selection; neither continuity nor choice of a global sampler.
def Bounded (D : Assignment) (a b c : Value) :=
  ∃ p q v w, lt p b ∧ lt b q ∧
    ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt c y → U y) →
      L p → U q → Mark D L U v w

-- Continuity at b is sufficient but no longer used as a hypothesis.
theorem of_continuous (h : NeutralSeam.AtSeam D a b c) : Bounded D a b c := by
  obtain ⟨Y,_,sy,cy,ct⟩ := h
  obtain ⟨⟨v,hv⟩,⟨w,hw⟩⟩ := CleanCut.inhabited sy cy
  obtain ⟨p,q,pb,bq,near⟩ := ct v w hv hw
  have ex := (name_exact (rat b)).2.2
  exact ⟨p,q,v,w,(ex p).1.mp pb,(ex q).2.mp bq,near⟩

#print axioms of_continuous

-- Precision k costs at most two endpoint cells, each trimmed to <1/(2k).
-- Only the local strip width changes; the declared mesh stays i+j.
theorem assemble (hk : 0<k) (ab : lt a b) (bc : lt b c)
    (o : Ordered D D a b) (t : Ordered D D b c) (h : Bounded D a b c)
    (hi : 0<i) (hj : 0<j) (e : Cover D a b A) (g : Cover D b c B) :
    ∃ H, Cover D a c H ∧ ∀ l u, Sum H a c (i+j) a c l u → Split A B a b c i j k a c l u := by
  obtain ⟨p,q,v,w,rb',bs',near⟩ := h
  have d := (rat b).core
  have lo : ∀ x, lt x a → (rat b).L x := fun _ h => tt h (weak ab)
  have up : ∀ x, lt c x → (rat b).U x := fun _ h => tl (weak bc) h
  obtain ⟨p1,q1,l1,u1,f1,lp1,uq1,m1⟩ := e.1 _ _ d lo (fun _ h => h)
  obtain ⟨p2,q2,l2,u2,f2,lp2,uq2,m2⟩ := g.1 _ _ d (fun _ h => h) up
  obtain ⟨K1,ev1,ew1⟩ := grow (2*k*delta l1 v) (2*k*delta w u1)
  obtain ⟨K2,ev2,ew2⟩ := grow (2*k*delta l2 v) (2*k*delta w u2)
  obtain ⟨M,e1,e2⟩ := grow K1 K2
  obtain ⟨K,mK,ijK⟩ := grow M (i+j)
  have pos : 0<i+j := by
    have z := orderJoin hi (weak hj)
    rw [Int.add_zero] at z
    exact z
  have hK := tri pos ijK
  obtain ⟨x,y,xb,by',bound⟩ := CutMesh.narrow d lp1 uq2 hK
  have narrow : ¬Sep (i+j) x y :=
    fun bad => bound (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos pos bad)) ijK))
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
  apply split hk ar rb bs sc hi e _ sum
  have nb : ¬ (rat b).L b := fun z => noLt (refl _) z
  have nu : ¬ (rat b).U b := fun z => noLt (refl _) z
  constructor
  · intro z rz zb
    have az := trans (weak ar) rz
    have small : ¬Sep i z b := fun bad => short hi hj narrow (CutMesh.left hi
      (trans (weak xr1) (trans (weak r1r) rz)) (CutMesh.right hi (weak by') bad))
    have trim : ¬Sep K z b := fun bad => bound (CutMesh.left hK
      (trans (weak xr1) (trans (weak r1r) rz)) (CutMesh.right hK (weak by') bad))
    exact ⟨_,_,.leaf az zb (refl _) small d lo (fun _ h => h) f1 (tt p1r1 (trans (weak r1r) rz)) uq1
      (fun h => noLt zb h) nb,BoundedSeam.small zb trim (tri ev1 (tri e1 mK)),
      BoundedSeam.small zb trim (tri ew1 (tri e1 mK))⟩
  intro z bz zs
  have zc := trans zs (weak sc)
  rw [comm i j] at narrow
  have small : ¬Sep j b z := fun bad => short hj hi narrow (CutMesh.left hj
      (weak xb) (CutMesh.right hj (trans zs (trans (weak ss1) (weak s1y))) bad))
  have trim : ¬Sep K b z := fun bad => bound (CutMesh.left hK
    (weak xb) (CutMesh.right hK (trans zs (trans (weak ss1) (weak s1y))) bad))
  exact ⟨_,_,.leaf (refl _) bz zc small d (fun _ h => h) up f2 lp2 (tl (trans zs (weak ss1)) s1q2)
      nu (fun h => noLt bz h),BoundedSeam.small bz trim (tri ev2 (tri e2 mK)),
      BoundedSeam.small bz trim (tri ew2 (tri e2 mK))⟩

#print axioms assemble


private theorem margin (h : lt x y) : ∃ k z, 0<k ∧ lt x z ∧ lt z y ∧ Sep k x z ∧ Sep k z y := by
  have p := mulPos x.pos y.pos
  have w := scale p (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at w
  have t := RelationalTail.halve (show Sep (x.d*y.d) x y from w)
  have hk := mulPos (positive 1) p
  exact ⟨_,_,hk,RelationalTail.pos hk t.1,RelationalTail.pos hk t.2,t⟩

theorem low (ab : lt a b) (bc : lt b c) (o : Ordered D D a b) (t' : Ordered D D b c) (d : Bounded D a b c)
    (s : IntrinsicSeam.LowerSum D D a b c p) : Low D a c p := by
  obtain ⟨q,r,⟨l,e,A,i,hi,f,g⟩,⟨u,t,B,j,hj,v,w⟩,h⟩ := s
  have pos : 0<i+j := by
    have a := orderJoin hi (weak hj)
    rw [Int.add_zero] at a
    exact a
  obtain ⟨k,m,hk,pm,mq,sl,su⟩ := margin h
  obtain ⟨H,wh,accept⟩ := assemble hk ab bc o t' d hi hj f v
  refine ⟨m,pm,H,i+j,pos,wh,?_⟩
  intro x y z
  obtain ⟨_,_,_,_,left,right,a',_⟩ := accept x y z
  have move := CutMesh.right hk (both (trans (weak e) (g _ _ left)) (trans (weak t) (w _ _ right))) su
  exact order (fun bad => a' (CutMesh.left hk (weak bad) move))

theorem high (ab : lt a b) (bc : lt b c) (o : Ordered D D a b) (t' : Ordered D D b c) (d : Bounded D a b c)
    (s : IntrinsicSeam.UpperSum D D a b c p) : High D a c p := by
  obtain ⟨q,r,⟨l,e,A,i,hi,f,g⟩,⟨u,t,B,j,hj,v,w⟩,h⟩ := s
  have pos : 0<i+j := by
    have a := orderJoin hi (weak hj)
    rw [Int.add_zero] at a
    exact a
  obtain ⟨k,m,hk,pm,mq,sl,su⟩ := margin h
  obtain ⟨H,wh,accept⟩ := assemble hk ab bc o t' d hi hj f v
  refine ⟨m,mq,H,i+j,pos,wh,?_⟩
  intro x y z
  obtain ⟨_,_,_,_,left,right,_,a'⟩ := accept x y z
  have move := CutMesh.left hk (both (trans (g _ _ left) (weak e)) (trans (w _ _ right) (weak t))) sl
  exact order (fun bad => a' (CutMesh.right hk (weak bad) move))

theorem located (ab : lt a b) (bc : lt b c) (o : Ordered D D a b) (t' : Ordered D D b c) (d : Bounded D a b c)
    (s : IntrinsicSeam.Exists D a b) (t : IntrinsicSeam.Exists D b c) :
    ∀ p q, lt p q → Low D a c p ∨ High D a c q :=
  fun p q h => ((IntrinsicSeam.sum_core s t).locate p q h).imp (low ab bc o t' d) (high ab bc o t' d)

#print axioms low
#print axioms high
#print axioms located

theorem additive (ab : lt a b) (bc : lt b c) (i : Bar a b) (j : Bar b c)
    (e : Ordered D D a b) (f : Ordered D D b c) (d : Bounded D a b c)
    (s : IntrinsicSeam.Exists D a b) (t : IntrinsicSeam.Exists D b c) :
    ∀ p, (Low D a c p ↔ ∃ q r, Low D a b q ∧ Low D b c r ∧ lt p (add q r)) ∧
      (High D a c p ↔ ∃ q r, High D a b q ∧ High D b c r ∧ lt (add q r) p) :=
  (IntrinsicSeam.criterion (weak ab) (weak bc) i j e f s t).mp (located ab bc e f d s t)

#print axioms additive
end BoundedSeam

