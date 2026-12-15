import LocalSecantAdmission
set_option autoImplicit false
namespace SeamSecant
open ModulusZone (Value)
open WindowSlope (le area)
open AdjacentSplice (Same delta same_trans)
open EndpointMotion (add)
open OrientedCut (neg)
open SignedOrderCore PairArithmetic
open GaugeReplay (carryLe carryAdd)
open CutAudit (lt)
open Spike.Stack (symV assoc)
open RelationalTail (Sep)
open MovingWindow (Near)
open WindowOscillation (InWindow)
open CanonicalSecant (reading)
variable {x y z c l u s t q : Value} {j : Int}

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
  rw [symV x r,symV y r]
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


private theorem reflect (h : lt x y) (p : le (area x y s) (area x y t)) : le s t := by
  have hd : 0<delta y x := (gap _ _).mp h
  have v := p
  dsimp only [le,area] at v
  have w : (y.d*x.d)*(delta y x*(s.v*t.d)) ≤ (y.d*x.d)*(delta y x*(t.v*s.d)) := by
    simp only [slide,timesComm,switch] at v ⊢
    exact v
  exact unscale hd (unscale (mulPos y.pos x.pos) w)

theorem sandwich (xy : lt x y) (xc : le x c) (cy : le c y)
    (e : Same (add (area x c s) (area c y t)) (area x y q))
    (ls : le l s) (lt' : le l t) (su : le s u) (tu : le t u) : le l q ∧ le q u := by
  constructor
  · exact reflect xy (carryLe (GaugeLedger.telescope _ _ _ _) e (both (scaleLe xc ls) (scaleLe cy lt')))
  exact reflect xy (carryLe e (GaugeLedger.telescope _ _ _ _) (both (scaleLe xc su) (scaleLe cy tu)))

theorem stitched {F D : Value → Value} (fr : ∀ {x y}, Same x y → Same (F x) (F y)) :
    Same (add (area x c (reading F D x c)) (area c y (reading F D c y))) (area x y (reading F D x y)) := by
  have p := carryAdd (CanonicalSecant.exact fr (x:=x) (y:=c) (D:=D))
    (CanonicalSecant.exact fr (x:=c) (y:=y) (D:=D))
  have e : add (add (F c) (neg (F x))) (add (F y) (neg (F c))) =
      add (add (F c) (add (F y) (neg (F x)))) (neg (F c)) := by
    rw [assoc,←assoc (neg (F x)),symV (neg (F x)),←assoc]
  exact same_trans p (same_trans (e ▸ Spike.Stack.Twin.Secant.Strip.Survey.Directed.cancel (F c) _)
    (CanonicalSecant.exact fr (x:=x) (y:=y) (D:=D)).symm)

private theorem between_near (hj : 0<j) {v : Value} (a : Near j s v) (b : Near j t v)
    (e : (le s q ∧ le q t) ∨ (le t q ∧ le q s)) : Near j q v := by
  rcases e with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨fun h => a.1 (CutMesh.left hj l h),fun h => b.2 (CutMesh.right hj r h)⟩
  exact ⟨fun h => b.1 (CutMesh.left hj l h),fun h => a.2 (CutMesh.right hj r h)⟩

theorem cross_near {F D : Value → Value} (fr : ∀ {x y}, Same x y → Same (F x) (F y))
    (xy : lt x y) (xc : le x c) (cy : le c y) (hj : 0<j)
    (h : Near j (reading F D x c) (D x)) (g : Near j (reading F D c y) (D x)) :
    Near j (reading F D x y) (D x) := by
  apply between_near hj h g
  let r := reading F D x c
  let t := reading F D c y
  have e := stitched fr (x:=x) (y:=y) (c:=c) (D:=D)
  by_cases p : r.v*t.d < t.v*r.d
  · exact .inl (sandwich xy xc cy e (refl _) (weak p) (weak p) (refl _))
  exact .inr (sandwich xy xc cy e (order p) (refl _) (refl _) (order p))

#print axioms sandwich
#print axioms stitched
#print axioms cross_near

private theorem near_transfer {p q r s : Value} (a : Same p q) (b : Same r s)
    (h : Near j p r) : Near j q s :=
  ⟨fun z => h.1 (GaugeReplay.carrySep a.symm b.symm z),fun z => h.2 (GaugeReplay.carrySep b.symm a.symm z)⟩

private theorem reach {x y c : Value} {k : Int}
    (hk : 0<k) (xc : le x c) (cy : le c y) (h : Near k x y) :
    Near k x c ∧ Near k c y :=
  ⟨⟨fun e => h.1 (CutMesh.right hk cy e),fun e => noLt xc (RelationalTail.pos hk e)⟩,
    ⟨fun e => h.1 (CutMesh.left hk xc e),fun e => noLt cy (RelationalTail.pos hk e)⟩⟩

def Local (F D : Value → Value) (a b : Value) :=
  ∀ j, 0<j → ∃ k : Int, 0<k ∧ ∀ x y, InWindow x a b → InWindow y a b →
    Near k x y → Near j (reading F D x y) (D x)

variable {a b : Value} {F D : Value → Value}

private theorem cross_ordered
    (fr : ∀ {x y}, Same x y → Same (F x) (F y))
    (dr : ∀ {x y}, Same x y → Same (D x) (D y))
    (xc : le x c) (cy : le c y) (hj : 0<j)
    (l : Near j (reading F D x c) (D x))
    (r : Near j (reading F D c y) (D x)) :
    Near j (reading F D x y) (D x) ∧ Near j (reading F D y x) (D x) := by
  by_cases e : x.v*y.d<y.v*x.d
  · have p := cross_near fr e xc cy hj l r
    have ne : ¬Same y x := fun z => noLt (GaugeReplay.carryLe rfl z (show le y y from refl _)) e
    have v := CanonicalSecant.unique_off (F:=F) (D:=D) ne
      (SignedQuotient.swap (CanonicalSecant.exact (F:=F) (D:=D) (x:=x) (y:=y) fr))
    exact ⟨p,near_transfer v rfl p⟩
  have k : Same x y := anti (trans xc cy) (order e)
  rw [CanonicalSecant.diagonal k,CanonicalSecant.diagonal k.symm]
  exact ⟨CanonicalSecant.same_near hj rfl,CanonicalSecant.same_near hj (dr k.symm)⟩

theorem local_glue (fr : ∀ {x y}, Same x y → Same (F x) (F y))
    (dr : ∀ {x y}, Same x y → Same (D x) (D y))
    (l : Local F D a c) (r : Local F D c b) (d : CompletedPacket.ValueMod D a b) :
    Local F D a b := by
  intro j hj
  have h2 : 0<2*j := mulPos (show (0:Int)<2 from positive 1) hj
  have h4 : 0<2*(2*j) := mulPos (show (0:Int)<2 from positive 1) h2
  obtain ⟨m,hm,f⟩ := l _ h4
  obtain ⟨n,hn,g⟩ := r _ h4
  obtain ⟨p,hp,w⟩ := d _ h4
  have mn := FiniteModulusSum.int_sum m n hm hn
  have mnP := FiniteModulusSum.int_sum (m+n) p (tri hm mn.1) hp
  refine ⟨_,tri hm (tri mn.1 mnP.1),?_⟩
  intro x y hx hy close
  have xw := FiniteModulusSum.monotone hm (tri mn.1 mnP.1) close
  have yw := FiniteModulusSum.monotone hn (tri mn.2 mnP.1) close
  have dw := FiniteModulusSum.monotone hp mnP.2 close
  have reduce4 {v z : Value} (h : Near (2*(2*j)) v z) : Near (2*j) v z := by
    have e := (FiniteModulusSum.int_sum (2*j) (2*j) h2 h2).1
    have eq : 2*(2*j)=2*j+2*j := by rw [show (2:Int)=1+1 from rfl,distributeLeft,Int.one_mul]
    rw [eq] at h
    exact FiniteModulusSum.monotone h2 e h
  have endpoint {v z : Value} (h : Near (2*j) v z) : Near j v z :=
    TubeAtlas.near_join h (CanonicalSecant.same_near h2 rfl)
  by_cases xc : x.v*c.d<c.v*x.d
  · by_cases yc : y.v*c.d<c.v*y.d
    · exact endpoint (reduce4 (f x y ⟨hx.1,weak xc⟩ ⟨hy.1,weak yc⟩ xw))
    have cc : InWindow c a b := ⟨trans hx.1 (weak xc),trans (order yc) hy.2⟩
    have f' := reduce4 (f x c ⟨hx.1,weak xc⟩ ⟨cc.1,refl _⟩ (reach hm (weak xc) (order yc) xw).1)
    have g' := g c y ⟨refl _,cc.2⟩ ⟨order yc,hy.2⟩ (reach hn (weak xc) (order yc) yw).2
    have dc := w x c hx cc (reach hp (weak xc) (order yc) dw).1
    exact endpoint (cross_ordered fr dr (weak xc) (order yc) h2 f'
      (TubeAtlas.near_join g' ⟨dc.2,dc.1⟩)).1
  by_cases yc : y.v*c.d<c.v*y.d
  · have cc : InWindow c a b := ⟨trans hy.1 (weak yc),trans (order xc) hx.2⟩
    have f' := reduce4 (f y c ⟨hy.1,weak yc⟩ ⟨cc.1,refl _⟩ (reach hm (weak yc) (order xc) ⟨xw.2,xw.1⟩).1)
    have g' := g c x ⟨refl _,cc.2⟩ ⟨order xc,hx.2⟩ (reach hn (weak yc) (order xc) ⟨yw.2,yw.1⟩).2
    have dc := w y c hy cc (reach hp (weak yc) (order xc) ⟨dw.2,dw.1⟩).1
    have h := (cross_ordered fr dr (weak yc) (order xc) h2 f' (TubeAtlas.near_join g' ⟨dc.2,dc.1⟩)).2
    exact TubeAtlas.near_join h (reduce4 (w y x hy hx ⟨dw.2,dw.1⟩))
  exact endpoint (reduce4 (g x y ⟨order xc,hx.2⟩ ⟨order yc,hy.2⟩ yw))

#print axioms local_glue


theorem value_glue {P : Value → Value} (am : le a c) (mb : le c b)
    (l : CompletedPacket.ValueMod P a c) (r : CompletedPacket.ValueMod P c b) :
    CompletedPacket.ValueMod P a b := by
  intro j hj
  have h2 : 0<2*j := mulPos (show (0:Int)<2 from positive 1) hj
  obtain ⟨m,hm,f⟩ := l _ h2
  obtain ⟨n,hn,g⟩ := r _ h2
  have mn := FiniteModulusSum.int_sum m n hm hn
  refine ⟨_,tri hm mn.1,?_⟩
  intro x y hx hy close
  have xw := FiniteModulusSum.monotone hm mn.1 close
  have yw := FiniteModulusSum.monotone hn mn.2 close
  have endpoint {v z : Value} (h : Near (2*j) v z) : Near j v z :=
    TubeAtlas.near_join h (CanonicalSecant.same_near h2 rfl)
  by_cases xc : x.v*c.d<c.v*x.d
  · by_cases yc : y.v*c.d<c.v*y.d
    · exact endpoint (f x y ⟨hx.1,weak xc⟩ ⟨hy.1,weak yc⟩ xw)
    exact TubeAtlas.near_join
      (f x c ⟨hx.1,weak xc⟩ ⟨am,refl _⟩ (reach hm (weak xc) (order yc) xw).1)
      (g c y ⟨refl _,mb⟩ ⟨order yc,hy.2⟩ (reach hn (weak xc) (order yc) yw).2)
  by_cases yc : y.v*c.d<c.v*y.d
  · have h := TubeAtlas.near_join
      (f y c ⟨hy.1,weak yc⟩ ⟨am,refl _⟩ (reach hm (weak yc) (order xc) ⟨xw.2,xw.1⟩).1)
      (g c x ⟨refl _,mb⟩ ⟨order xc,hx.2⟩ (reach hn (weak yc) (order xc) ⟨yw.2,yw.1⟩).2)
    exact ⟨h.2,h.1⟩
  exact endpoint (g x y ⟨order xc,hx.2⟩ ⟨order yc,hy.2⟩ yw)

#print axioms value_glue
def glue (am : le a c) (mb : le c b)
    (fr : ∀ {x y}, Same x y → Same (F x) (F y))
    (dr : ∀ {x y}, Same x y → Same (D x) (D y))
    (fl : CompletedPacket.ValueMod F a c) (gr : CompletedPacket.ValueMod F c b)
    (dl : CompletedPacket.ValueMod D a c) (dd : CompletedPacket.ValueMod D c b)
    (l : Local F D a c) (r : Local F D c b) : WindowPacket.Packet a b :=
  let fm := value_glue am mb fl gr
  let dm := value_glue am mb dl dd
  LocalSecantAdmission.admission (trans am mb) fr dr fm dm (local_glue fr dr l r dm)

#print axioms glue
end SeamSecant
