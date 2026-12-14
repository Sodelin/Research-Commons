import GaugeComparison
set_option autoImplicit false
namespace IntrinsicGauge
open ModulusZone (Value)
open RelationalTail (Family Late Supply Below Sep lower_cutoff Cauchy Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open AdjacentSplice (delta)
open EndpointMotion (add)
open CompletedGauge (Derivative Division chart cousin Chart)
open GaugeLedger (Ledger readings bracket small convergence)
open GaugeWindow (increment)
open GaugeComparison (Ordered)
open CutAudit (lt Core)
abbrev Assignment := (Value → Prop) → (Value → Prop) → Family → Prop
abbrev Gauge := (Value → Prop) → (Value → Prop) → Value → Value → Value → Value → Prop
variable {a b x y z l u p q : Value} {j k : Int} {F G : Family}
variable {P : Value → Family} {D E : Assignment} {A B : Gauge}

-- No primitives or derivatives in these definitions. A patch carries
-- an open neighborhood (p,q) and rational ordinate enclosure (l,u).
def Cover (D : Assignment) (a b : Value) (A : Gauge) :=
  (∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∃ p q l u, A L U p q l u ∧ L p ∧ U q ∧
      ∃ Y, D L U Y ∧ Supply Y ∧ Cauchy Y ∧ Lower Y l ∧ Upper Y u) ∧
  ∀ L U p q l u, A L U p q l u → L p ∧ U q ∧
    ∃ Y, D L U Y ∧ Supply Y ∧ Cauchy Y ∧ Lower Y l ∧ Upper Y u

-- Every finite ordered partition with rational seams, completed tags,
-- and patches admitted by A. The output is a pair of weighted sums.
inductive Sum (A : Gauge) (a b : Value) (k : Int) :
    Value → Value → Value → Value → Prop where
  | leaf {x y L U p q l u} : le a x → le x y → le y b → ¬Sep k x y →
      Core L U → (∀ t, lt t a → L t) → (∀ t, lt b t → U t) →
      A L U p q l u → lt p x → lt y q → ¬U x → ¬L y →
      Sum A a b k x y (area x y l) (area x y u)
  | join {x y z l u i o} : Sum A a b k x y l u → Sum A a b k y z i o →
      Sum A a b k x z (add l i) (add u o)

def Low (D : Assignment) (a b p : Value) :=
  ∃ r, lt p r ∧ ∃ A k, 0<k ∧ Cover D a b A ∧ ∀ l u, Sum A a b k a b l u → le r l

def High (D : Assignment) (a b p : Value) :=
  ∃ r, lt r p ∧ ∃ A k, 0<k ∧ Cover D a b A ∧ ∀ l u, Sum A a b k a b l u → le u r

-- Rational order calculations adapted from GaugeComparison.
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



def Pair (A B : Gauge) (a b : Value) (j k : Int) (x y : Value) :=
  ∃ l u v w, Sum A a b j x y l u ∧ Sum B a b k x y v w ∧ le l w

-- Arbitrary covers can be intersected at the same completed tag,
-- without selecting a common chart, ordinate or mesh beforehand.
theorem cross (ab : le a b) (bar : GaugeBar.Bar a b)
    (s : Cover D a b A) (t : Cover E a b B)
    (o : Ordered D E a b) (hj : 0<j) (hk : 0<k) :
    Pair A B a b j k a b := by
  have grow {r v : Int} (h : 0<v) : r≤r+v := by
    have w := orderJoin (refl r) (weak h)
    rw [Int.add_zero] at w
    exact w
  have jg : j≤j+k := grow hk
  have kg : k≤j+k := by rw [comm];exact grow hj
  have local' : Division (Pair A B a b j k) a b := by
    apply cousin ab (tri hj jg) bar
    intro L U c lo hi
    obtain ⟨p,q,l,u,f,lp,uq,Y,dy,sy,cy,ly,_⟩ := s.1 L U c lo hi
    obtain ⟨r,z,v,w,i,lr,uz,Z,ez,sz,cz,_,wz⟩ := t.1 L U c lo hi
    have yz := o L U c lo hi Y Z dy ez sy sz cy cz
    have lw := weak (CleanCut.separated sz (RelationalTail.lower_transfer sy yz ly) wz)
    obtain ⟨m,ml,pm,rm⟩ : ∃ m, L m ∧ le p m ∧ le r m := by
      by_cases e : p.v*r.d<r.v*p.d
      · exact ⟨r,lr,weak e,refl _⟩
      exact ⟨p,lp,refl _,order e⟩
    obtain ⟨n,nu,nq,nz⟩ : ∃ n, U n ∧ le n q ∧ le n z := by
      by_cases e : q.v*z.d<z.v*q.d
      · exact ⟨q,uq,refl _,weak e⟩
      exact ⟨z,uz,order e,refl _⟩
    refine ⟨m,n,ml,nu,?_⟩
    intro x y ax xy yb mx yn nx ny narrow
    have short {r : Int} (hr : 0<r) (e : r≤j+k) : ¬Sep r x y := fun bad =>
      narrow (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hr bad)) e))
    exact ⟨_,_,_,_,.leaf ax xy yb (short hj jg) c lo hi f (tl pm mx) (tt yn nq) nx ny,
      .leaf ax xy yb (short hk kg) c lo hi i (tl rm mx) (tt yn nz) nx ny,scaleLe xy lw⟩
  have collapse {x y : Value} (d : Division (Pair A B a b j k) x y) :
      Pair A B a b j k x y := by
    induction d with
    | leaf w => exact w
    | split _ _ left right =>
      obtain ⟨_,_,_,_,e,f,u⟩ := left
      obtain ⟨_,_,_,_,r,z,v⟩ := right
      exact ⟨_,_,_,_,.join e r,.join f z,both u v⟩
  exact collapse local'

theorem separated (ab : le a b) (bar : GaugeBar.Bar a b) (o : Ordered D E a b)
    (l : Low D a b p) (u : High E a b q) : lt p q := by
  obtain ⟨r,pr,A,j,hj,s,f⟩ := l
  obtain ⟨v,vq,B,k,hk,t,g⟩ := u
  obtain ⟨_,_,_,_,i,h,w⟩ := cross ab bar s t o hj hk
  exact tl (trans (weak pr) (trans (f _ _ i) (trans w (g _ _ h)))) vq

#print axioms cross
#print axioms separated

-- A primitive provides a witness for existence of sufficiently
-- accurate covering relations. It is absent from the definition.
theorem witness (h : Derivative P D a b) (s : EndpointTest.Supplied P a b)
    (hj : 0<j) : Cover D a b (Chart P D a b j) := by
  have r : ∀ L U p q l u, Chart P D a b j L U p q l u → L p ∧ U q ∧
      ∃ Y, D L U Y ∧ Supply Y ∧ Cauchy Y ∧ Lower Y l ∧ Upper Y u :=
    fun _ _ _ _ _ _ e => ⟨e.1,e.2.1,e.2.2.2.1⟩
  refine ⟨?_,r⟩
  intro L U c lo hi
  obtain ⟨p,q,l,u,f⟩ := chart h s hj L U c lo hi
  exact ⟨p,q,l,u,f,r L U p q l u f⟩

theorem recode (d : Sum (Chart P D a b j) a b k x y l u) :
    Ledger P D a b j k x y l u := by
  induction d with
  | leaf ax xy yb n c lo hi f px yq nx ny =>
    exact .leaf ax xy yb n c lo hi f px yq nx ny
  | join _ _ i o => exact .join i o

theorem fine (ab : le a b) (h : Derivative P D a b) (s : EndpointTest.Supplied P a b)
    (n : Nat) : ∃ A k, 0<k ∧ Cover D a b A ∧ ∀ l u, Sum A a b k a b l u →
      readings P D a b n l ∧ readings P D a b n u := by
  let q := (Int.ofNat n+1)*delta b a
  have j : 0<q+1 := by
    have e := orderJoin ab (refl (-(a.v*b.d)))
    rw [inverse] at e
    have w := scale (positive n) e
    rw [Int.mul_zero] at w
    exact weakStrict w (show q<q+1 from refl _)
  have p : q<(q+1)*(b.d*a.d) := by
    have r := scale j (show 1≤b.d*a.d from mulPos b.pos a.pos)
    rw [timesComm _ 1,Int.one_mul] at r
    exact r
  refine ⟨_,_,positive n,witness h s j,?_⟩
  intro l u d
  have i := recode d
  obtain ⟨_,_,lu,g⟩ := bracket i s j
  have e := small (positive n) j p g
  exact ⟨⟨_,_,l,u,j,positive n,i,e,refl _,lu⟩,⟨_,_,l,u,j,positive n,i,e,lu,refl _⟩⟩

theorem complete (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : Derivative P D a b) (s : EndpointTest.Supplied P a b) (p : Value) :
    (Lower (increment P a b) p → Low D a b p) ∧ (Upper (increment P a b) p → High D a b p) := by
  obtain ⟨sr,cr,_,w⟩ := convergence ab bar h s
  have cut := CleanCut.cut sr cr
  constructor
  · intro t
    obtain ⟨r,e,k,hk,n,f⟩ := cut.rounded_lower p ((w p).1.mpr t)
    obtain ⟨A,m,hm,g,q⟩ := fine ab h s n
    exact ⟨r,e,A,m,hm,g,fun l u i => weak (RelationalTail.pos hk
      (f l ⟨n,Nat.le_refl _,(q l u i).1⟩))⟩
  intro t
  obtain ⟨r,e,k,hk,n,f⟩ := cut.rounded_upper p ((w p).2.mpr t)
  obtain ⟨A,m,hm,g,q⟩ := fine ab h s n
  exact ⟨r,e,A,m,hm,g,fun l u i => weak (RelationalTail.pos hk
    (f u ⟨n,Nat.le_refl _,(q l u i).2⟩))⟩

theorem criterion (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : Derivative P D a b) (s : EndpointTest.Supplied P a b)
    (o : Ordered D D a b) (p : Value) :
    (Low D a b p ↔ Lower (increment P a b) p) ∧
    (High D a b p ↔ Upper (increment P a b) p) := by
  have c := CleanCut.cut (PrimitiveIncrement.supply (s b ab (refl _)) (s a (refl _) ab))
    (PrimitiveIncrement.below (CompletedGauge.coherent h ab (refl _))
      (CompletedGauge.coherent h (refl _) ab))
  refine ⟨⟨?_,(complete ab bar h s p).1⟩,⟨?_,(complete ab bar h s p).2⟩⟩
  · rintro ⟨r,e,A,j,hj,f,t⟩
    apply (c.located p r e).resolve_right
    intro bad
    obtain ⟨v,w,B,k,hk,g,d⟩ := (complete ab bar h s r).2 bad
    obtain ⟨_,_,_,_,i,m,q⟩ := cross ab bar f g o hj hk
    exact noLt (trans (t _ _ i) (trans q (d _ _ m))) w
  rintro ⟨r,e,A,j,hj,f,t⟩
  apply (c.located r p e).resolve_left
  intro bad
  obtain ⟨v,w,B,k,hk,g,d⟩ := (complete ab bar h s r).1 bad
  obtain ⟨_,_,_,_,i,m,q⟩ := cross ab bar g f o hk hj
  exact noLt (trans (d _ _ i) (trans q (t _ _ m))) w

#print axioms witness
#print axioms recode
#print axioms fine
#print axioms complete
#print axioms criterion

-- Informative nonvacuity for every covering gauge, not just those
-- furnished by a primitive.
theorem admitted (ab : le a b) (bar : GaugeBar.Bar a b) (o : Ordered D D a b)
    (f : Cover D a b A) (hk : 0<k) : ∃ l u, Sum A a b k a b l u := by
  obtain ⟨l,u,_,_,e,_,_⟩ := cross ab bar f f o hk hk
  exact ⟨l,u,e⟩

theorem cut (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : Derivative P D a b) (s : EndpointTest.Supplied P a b)
    (o : Ordered D D a b) :
    Core (Low D a b) (High D a b) ∧ (∃ p, Low D a b p) ∧ (∃ q, High D a b q) := by
  have w := criterion ab bar h s o
  have c := CleanCut.cut (PrimitiveIncrement.supply (s b ab (refl _)) (s a (refl _) ab))
    (PrimitiveIncrement.below (CompletedGauge.coherent h ab (refl _))
      (CompletedGauge.coherent h (refl _) ab))
  obtain ⟨v,f⟩ := c.inhabited_lower
  obtain ⟨z,g⟩ := c.inhabited_upper
  refine ⟨⟨?_,?_,?_,?_⟩,⟨v,(w v).1.mpr f⟩,⟨z,(w z).2.mpr g⟩⟩
  · exact fun _ l u => noLt (refl _) (separated ab bar o l u)
  · exact fun p q e => (c.located p q e).imp (w p).1.mpr (w q).2.mpr
  · intro p l
    obtain ⟨q,e,t⟩ := c.rounded_lower p ((w p).1.mp l)
    exact ⟨q,e,(w q).1.mpr t⟩
  intro p u
  obtain ⟨q,e,t⟩ := c.rounded_upper p ((w p).2.mp u)
  exact ⟨q,e,(w q).2.mpr t⟩

#print axioms admitted
#print axioms cut
end IntrinsicGauge
