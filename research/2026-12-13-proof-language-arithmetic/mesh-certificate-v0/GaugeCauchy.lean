import IntrinsicGauge
set_option autoImplicit false
namespace GaugeCauchy
open ModulusZone (Value)
open SignedOrderCore PairArithmetic
open WindowSlope (le)
open RelationalTail (Sep mid)
open CutAudit (lt Core)
open GaugeComparison (Ordered)
open IntrinsicGauge (Assignment Gauge Cover Sum Low High cross separated)
variable {a b p q x y z l u : Value} {D : Assignment} {A B : Gauge} {j k : Int}

-- The two sums are independent, not two ends of a single ledger.
def Cauchy (D : Assignment) (a b : Value) :=
  ∀ t : Int, 0<t → ∃ A k, 0<k ∧ Cover D a b A ∧
    ∀ l u v w, Sum A a b k a b l u → Sum A a b k a b v w → ¬Sep t l w

def Integrable (D : Assignment) (a b : Value) :=
  Core (Low D a b) (High D a b) ∧ (∃ p, Low D a b p) ∧ (∃ q, High D a b q)

private theorem start (h : lt x y) : Sep (x.d*y.d) x y := by
  have w := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at w
  exact w

private theorem halves (h : lt x y) : lt x (mid x y) ∧ lt (mid x y) y := by
  obtain ⟨a',b'⟩ := RelationalTail.halve (start h)
  have p := mulPos (positive 1) (mulPos x.pos y.pos)
  exact ⟨RelationalTail.pos p a',RelationalTail.pos p b'⟩

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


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




theorem located (ab : le a b) (bar : GaugeBar.Bar a b) (o : Ordered D D a b)
    (h : Cauchy D a b) (pq : lt p q) : Low D a b p ∨ High D a b q := by
  have t := mulPos (positive 1) (mulPos p.pos q.pos)
  have v := mulPos (positive 1) t
  obtain ⟨A,m,hm,c,narrow⟩ := h _ v
  obtain ⟨l,u,w,z,g,f,lz⟩ := cross ab bar c c o hm hm
  rcases RelationalTail.split (start pq) l with pl|lq
  · obtain ⟨i,j'⟩ := RelationalTail.halve pl
    refine .inl ⟨_,RelationalTail.pos v i,A,m,hm,c,?_⟩
    intro x y d
    exact order (fun bad => narrow x y w z d f
      (CutMesh.left v (weak bad) (CutMesh.right v lz j')))
  obtain ⟨i,j'⟩ := RelationalTail.halve lq
  refine .inr ⟨_,RelationalTail.pos v j',A,m,hm,c,?_⟩
  intro x y d
  exact order (fun bad => narrow l u x y g d (CutMesh.right v (weak bad) i))

private theorem around (x : Value) :
    lt (GaugeBalls.low x _ (positive 0)) x ∧ lt x (GaugeBalls.high x _ (positive 0)) := by
  have e : ¬Sep 1 x x := fun b' => noLt (refl _) (RelationalTail.pos (positive 0) b')
  exact (GaugeBalls.interval (positive 0)).mpr ⟨e,e⟩

theorem inhabited (ab : le a b) (bar : GaugeBar.Bar a b) (o : Ordered D D a b)
    (h : Cauchy D a b) : (∃ p, Low D a b p) ∧ (∃ q, High D a b q) := by
  have one : (0:Int)<1 := positive 0
  obtain ⟨A,m,hm,c,narrow⟩ := h 1 one
  obtain ⟨l,u,w,z,g,f,_⟩ := cross ab bar c c o hm hm
  constructor
  · refine ⟨_,_,(around (GaugeBalls.low z _ one)).1,A,m,hm,c,?_⟩
    intro x y d
    by_cases e : z.v*x.d<x.v*z.d
    · exact trans (weak (around z).1) (weak e)
    exact weak ((GaugeBalls.interval (t:=z) (x:=x) one).mpr
      ⟨narrow x y w z d f,fun b' => e (RelationalTail.pos one b')⟩).1
  refine ⟨_,_,(around (GaugeBalls.high l _ one)).2,A,m,hm,c,?_⟩
  intro x y d
  by_cases e : y.v*l.d<l.v*y.d
  · exact trans (weak e) (weak (around l).2)
  exact weak ((GaugeBalls.interval (t:=l) (x:=y) one).mpr
    ⟨fun b' => e (RelationalTail.pos one b'),narrow l u x y g d⟩).2

theorem cut (ab : le a b) (bar : GaugeBar.Bar a b) (o : Ordered D D a b)
    (h : Cauchy D a b) : Integrable D a b := by
  refine ⟨⟨fun _ i j' => noLt (refl _) (separated ab bar o i j'),
    fun _ _ => located ab bar o h,?_,?_⟩,inhabited ab bar o h⟩
  · rintro p ⟨r,pr,e⟩
    exact ⟨_,(halves pr).1,r,(halves pr).2,e⟩
  rintro p ⟨r,rp,e⟩
  exact ⟨_,(halves rp).2,r,(halves rp).1,e⟩

#print axioms located
#print axioms inhabited
#print axioms cut

-- Intersect neighborhoods but retain only A's lower threshold and
-- B's upper one. The two readings may come from unrelated names.
def meet (A B : Gauge) (a b : Value) : Gauge :=
  fun L U p q l u => Core L U ∧ (∀ x, lt x a → L x) ∧ (∀ y, lt b y → U y) ∧
    L p ∧ U q ∧ ∃ p₁ q₁ p₂ q₂ r s,
      A L U p₁ q₁ l r ∧ B L U p₂ q₂ s u ∧ le p₁ p ∧ le p₂ p ∧ le q q₁ ∧ le q q₂

theorem covers (o : Ordered D D a b) (f : Cover D a b A) (g : Cover D a b B) :
    Cover D a b (meet A B a b) := by
  have valid : ∀ L U p q l u, meet A B a b L U p q l u → L p ∧ U q ∧
      ∃ Y, D L U Y ∧ RelationalTail.Supply Y ∧ RelationalTail.Cauchy Y ∧
        RelationalTail.Lower Y l ∧ RelationalTail.Upper Y u := by
    rintro L U p q l u ⟨c,lo,hi,lp,uq,_,_,_,_,_,_,r,s,_⟩
    obtain ⟨_,_,Y,dy,sy,cy,yl,_⟩ := f.2 _ _ _ _ _ _ r
    obtain ⟨_,_,Z,dz,sz,cz,_,zu⟩ := g.2 _ _ _ _ _ _ s
    exact ⟨lp,uq,Z,dz,sz,cz,RelationalTail.lower_transfer sy
      (o L U c lo hi Y Z dy dz sy sz cy cz) yl,zu⟩
  refine ⟨?_,valid⟩
  intro L U c lo hi
  obtain ⟨p,q,l,r,w,lp,uq,_⟩ := f.1 L U c lo hi
  obtain ⟨x,y,s,u,e,lx,uy,_⟩ := g.1 L U c lo hi
  obtain ⟨m,ml,pm,xm⟩ : ∃ m, L m ∧ le p m ∧ le x m := by
    by_cases h : p.v*x.d<x.v*p.d
    · exact ⟨x,lx,weak h,refl _⟩
    exact ⟨p,lp,refl _,order h⟩
  obtain ⟨n,nu,nq,ny⟩ : ∃ n, U n ∧ le n q ∧ le n y := by
    by_cases h : q.v*y.d<y.v*q.d
    · exact ⟨q,uq,refl _,weak h⟩
    exact ⟨y,uy,order h,refl _⟩
  have t : meet A B a b L U m n l u :=
    ⟨c,lo,hi,ml,nu,p,q,x,y,r,s,w,e,pm,xm,nq,ny⟩
  exact ⟨m,n,l,u,t,valid _ _ _ _ _ _ t⟩

private theorem grow {r v : Int} (h : 0<v) : r≤r+v := by
  have w := orderJoin (refl r) (weak h)
  rw [Int.add_zero] at w
  exact w

theorem project (hj : 0<j) (hk : 0<k) (d : Sum (meet A B a b) a b (j+k) x y l u) :
    ∃ r s, Sum A a b j x y l r ∧ Sum B a b k x y s u := by
  induction d with
  | @leaf x y L U p q l u ax xy yb narrow c lo hi w px yq nx ny =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,e,f,pm,xm,nq,nz⟩ := w
    have short {r : Int} (hr : 0<r) (i : r≤j+k) : ¬Sep r x y := fun bad =>
      narrow (tri bad (rightScale ((gap _ _).mp (RelationalTail.pos hr bad)) i))
    exact ⟨_,_,.leaf ax xy yb (short hj (grow hk)) c lo hi e (tl pm px) (tt yq nq) nx ny,
      .leaf ax xy yb (short hk (by rw [comm];exact grow hj)) c lo hi f
        (tl xm px) (tt yq nz) nx ny⟩
  | join _ _ left right =>
    obtain ⟨_,_,i,j'⟩ := left
    obtain ⟨_,_,r,t⟩ := right
    exact ⟨_,_,.join i r,.join j' t⟩

theorem necessary (o : Ordered D D a b) (h : Integrable D a b) : Cauchy D a b := by
  obtain ⟨c,⟨_,l⟩,⟨_,r⟩⟩ := h
  intro t ht
  obtain ⟨p,q,⟨v,pv,A,j,hj,f,g⟩,⟨w,wq,B,k,hk,m,n⟩,small⟩ := CutMesh.narrow c l r ht
  refine ⟨_,j+k,tri hj (grow hk),covers o f m,?_⟩
  intro x y a' b' e i bad
  obtain ⟨_,_,d,_⟩ := project hj hk e
  obtain ⟨_,_,_,z'⟩ := project hj hk i
  exact small (CutMesh.left ht (trans (weak pv) (g _ _ d))
    (CutMesh.right ht (trans (n _ _ z') (weak wq)) bad))

theorem criterion (ab : le a b) (bar : GaugeBar.Bar a b) (o : Ordered D D a b) :
    Cauchy D a b ↔ Integrable D a b :=
  ⟨cut ab bar o,necessary o⟩

#print axioms covers
#print axioms project
#print axioms necessary
#print axioms criterion
end GaugeCauchy
