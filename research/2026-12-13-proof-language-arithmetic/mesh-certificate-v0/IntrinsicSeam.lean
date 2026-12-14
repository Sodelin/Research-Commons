import IntrinsicGauge
import PureSeam
set_option autoImplicit false
namespace IntrinsicSeam
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open CutAudit (lt Core)
open EndpointMotion (add)
open IntrinsicGauge (Assignment Gauge Cover Sum Low High cross)
open GaugeComparison (Ordered)
open GaugeBar (Bar)
open CutHost (Point name name_exact total)
open RelationalTail (Supply Cauchy Lower Upper)
variable {a b c d x y z p q r l u : Value} {k : Int} {D E F : Assignment} {A : Gauge}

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




-- A total cover on the larger window remains total on each piece.
theorem restrict (ax : le a x) (yb : le y b) (h : Cover D a b A) : Cover D x y A :=
  ⟨fun L U c lo hi => h.1 L U c (fun _ e => lo _ (tt e ax)) (fun _ e => hi _ (tl yb e)), h.2⟩

theorem extend (ax : le a x) (yb : le y b) (h : Sum A x y k c d l u) : Sum A a b k c d l u := by
  induction h with
  | leaf f g t n w lo hi tag i j s e =>
    exact .leaf (trans ax f) g (trans t yb) n w
      (fun _ e => lo _ (tt e ax)) (fun _ e => hi _ (tl yb e)) tag i j s e
  | join _ _ i j => exact .join i j

-- No shared parameter, assignment, gauge or seam tag is needed.
theorem upper_test (ab : le a b) (bc : le b c) (i : Bar a b) (j : Bar b c)
    (e : Ordered D E a b) (f : Ordered D F b c)
    (w : Low D a c p) (s : High E a b q) (t : High F b c r) : lt p (add q r) := by
  obtain ⟨h,ph,A,k,hk,wa,g⟩ := w
  obtain ⟨v,vq,B,m,hm,sb,o⟩ := s
  obtain ⟨u,ur,C,n,hn,tc,l⟩ := t
  obtain ⟨_,_,_,_,a1,b1,z1⟩ := cross ab i (restrict (refl _) bc wa) sb e hk hm
  obtain ⟨_,_,_,_,a2,c2,z2⟩ := cross bc j (restrict ab (refl _) wa) tc f hk hn
  have left := g _ _ (.join (extend (refl _) bc a1) (extend ab (refl _) a2))
  exact tt ph (trans left (both (trans z1 (trans (o _ _ b1) (weak vq))) (trans z2 (trans (l _ _ c2) (weak ur)))))

theorem lower_test (ab : le a b) (bc : le b c) (i : Bar a b) (j : Bar b c)
    (e : Ordered E D a b) (f : Ordered F D b c)
    (w : High D a c p) (s : Low E a b q) (t : Low F b c r) : lt (add q r) p := by
  obtain ⟨h,ph,A,k,hk,wa,g⟩ := w
  obtain ⟨v,vq,B,m,hm,sb,o⟩ := s
  obtain ⟨u,ur,C,n,hn,tc,l⟩ := t
  obtain ⟨_,_,_,_,b1,a1,z1⟩ := cross ab i sb (restrict (refl _) bc wa) e hm hk
  obtain ⟨_,_,_,_,c2,a2,z2⟩ := cross bc j tc (restrict ab (refl _) wa) f hn hk
  have right := g _ _ (.join (extend (refl _) bc a1) (extend ab (refl _) a2))
  exact tl (trans (both (trans (weak vq) (trans (o _ _ b1) z1)) (trans (weak ur) (trans (l _ _ c2) z2))) right) ph

#print axioms restrict
#print axioms extend
#print axioms upper_test
#print axioms lower_test

def Exists (D : Assignment) (a b : Value) :=
  Core (Low D a b) (High D a b) ∧ (∃ x, Low D a b x) ∧ (∃ y, High D a b y)

def point (d : Exists D a b) : Point := ⟨_,_,d.1,d.2.1,d.2.2⟩

def LowerSum (E F : Assignment) (a b c p : Value) :=
  ∃ q r, Low E a b q ∧ Low F b c r ∧ lt p (add q r)
def UpperSum (E F : Assignment) (a b c p : Value) :=
  ∃ q r, High E a b q ∧ High F b c r ∧ lt (add q r) p

theorem sum_core (s : Exists E a b) (t : Exists F b c) :
    Core (LowerSum E F a b c) (UpperSum E F a b c) := by
  let X := name (point s)
  let Y := name (point t)
  obtain ⟨sx,cx,ex⟩ := name_exact (point s)
  obtain ⟨sy,cy,ey⟩ := name_exact (point t)
  have ct : Cauchy (total X Y) := PrimitiveIncrement.below cx (OrientedCut.cauchy cy)
  have exact' : MovingSeam.Exact X Y (total X Y) := by
    intro n
    obtain ⟨x,u⟩ := sx n
    obtain ⟨y,v⟩ := sy n
    exact ⟨x,y,u,v,CutHost.total_late.mpr ⟨x,y,u,v,rfl⟩⟩
  obtain ⟨_,_,st,w⟩ := PureSeam.exact_cuts exact' cx cy ct
  have e (p : Value) : (Lower (total X Y) p ↔ LowerSum E F a b c p) ∧
      (Upper (total X Y) p ↔ UpperSum E F a b c p) := by
    constructor
    · apply (w p).1.trans
      constructor
      · rintro ⟨q,r,i,j,h⟩
        exact ⟨q,r,(ex q).1.mp i,(ey r).1.mp j,h⟩
      rintro ⟨q,r,i,j,h⟩
      exact ⟨q,r,(ex q).1.mpr i,(ey r).1.mpr j,h⟩
    apply (w p).2.trans
    constructor
    · rintro ⟨q,r,i,j,h⟩
      exact ⟨q,r,(ex q).2.mp i,(ey r).2.mp j,h⟩
    rintro ⟨q,r,i,j,h⟩
    exact ⟨q,r,(ex q).2.mpr i,(ey r).2.mpr j,h⟩
  have g := MetricChart.core st ct
  constructor
  · exact fun p i j => g.apart p ((e p).1.mpr i) ((e p).2.mpr j)
  · exact fun p q h => (g.locate p q h).imp (e p).1.mp (e q).2.mp
  · intro p i
    obtain ⟨q,h,f⟩ := g.left p ((e p).1.mpr i)
    exact ⟨_,h,(e q).1.mp f⟩
  intro p i
  obtain ⟨q,h,f⟩ := g.right p ((e p).2.mpr i)
  exact ⟨_,h,(e q).2.mp f⟩

theorem sound (ab : le a b) (bc : le b c) (i : Bar a b) (j : Bar b c)
    (de : Ordered D E a b) (df : Ordered D F b c)
    (ed : Ordered E D a b) (fd : Ordered F D b c)
    (s : Exists E a b) (t : Exists F b c) (p : Value) :
    (Low D a c p → LowerSum E F a b c p) ∧ (High D a c p → UpperSum E F a b c p) := by
  have g := sum_core s t
  constructor
  · rintro ⟨r,h,A,k,hk,w,v⟩
    obtain ⟨q,l,u⟩ := (CutHost.rat r).core.left p h
    apply (g.locate p q l).resolve_right
    rintro ⟨x,y,m,n,e⟩
    exact noLt (weak (upper_test ab bc i j de df ⟨r,u,A,k,hk,w,v⟩ m n)) e
  rintro ⟨r,h,A,k,hk,w,v⟩
  obtain ⟨q,l,u⟩ := (CutHost.rat r).core.right p h
  apply (g.locate q p l).resolve_left
  rintro ⟨x,y,m,n,e⟩
  exact noLt (weak (lower_test ab bc i j ed fd ⟨r,u,A,k,hk,w,v⟩ m n)) e

theorem additive (ab : le a b) (bc : le b c) (i : Bar a b) (j : Bar b c)
    (de : Ordered D E a b) (df : Ordered D F b c)
    (ed : Ordered E D a b) (fd : Ordered F D b c)
    (s : Exists E a b) (t : Exists F b c)
    (located : ∀ x y, lt x y → Low D a c x ∨ High D a c y) (p : Value) :
    (Low D a c p ↔ LowerSum E F a b c p) ∧ (High D a c p ↔ UpperSum E F a b c p) := by
  have g := sound ab bc i j de df ed fd s t p
  refine ⟨⟨g.1,?_⟩,⟨g.2,?_⟩⟩
  · rintro ⟨q,r,l,u,h⟩
    exact (located p _ h).resolve_right (fun bad =>
      noLt (refl _) (lower_test ab bc i j ed fd bad l u))
  rintro ⟨q,r,l,u,h⟩
  exact (located _ p h).resolve_left (fun bad =>
    noLt (refl _) (upper_test ab bc i j de df bad l u))

#print axioms sum_core
#print axioms sound
#print axioms additive

-- Locatedness of the whole is exactly the remaining bridge, not a
-- hidden assumption of the forward bound. No positivity of outputs.
theorem criterion (ab : le a b) (bc : le b c) (i : Bar a b) (j : Bar b c)
    (e : Ordered D D a b) (f : Ordered D D b c)
    (s : Exists D a b) (t : Exists D b c) :
    (∀ x y, lt x y → Low D a c x ∨ High D a c y) ↔
    (∀ p, (Low D a c p ↔ ∃ q r, Low D a b q ∧ Low D b c r ∧ lt p (add q r)) ∧
          (High D a c p ↔ ∃ q r, High D a b q ∧ High D b c r ∧ lt (add q r) p)) := by
  constructor
  · exact additive ab bc i j e f e f s t
  intro h x y w
  exact ((sum_core s t).locate x y w).imp (h x).1.mpr (h y).2.mpr

#print axioms criterion
end IntrinsicSeam
