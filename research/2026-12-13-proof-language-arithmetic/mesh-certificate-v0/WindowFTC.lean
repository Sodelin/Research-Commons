import WindowRate
set_option autoImplicit false
namespace WindowFTC
open RealGrid (Partition complete realize)
open ClosureTag (Adheres Estimate)
open CutHost (Point rat less)
open PiecewiseMesh (pair assemble)
open RateGate (Ready)
open RelationalTail (Sep lower_cutoff)
open WidthCancel (scaled)
open FreeSeam OrdinaryTag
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

private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem cofinal (k : Int) : ∃ n, k≤stage n := by
  by_cases h : 0<k
  · obtain ⟨n,e⟩ := oneRep h
    exact ⟨n,e.symm ▸ refl _⟩
  exact ⟨0,tri (order h) (weak (positive 0))⟩



variable {X Y Z T V : Point} {S U : Family} {G : Graph} {v w : Value} {n : Nat}



open RealWindow (Span readings)
open RealGrid (guess)
open RationalDensity (Band values)
open WindowRate (rate secant)
open CutShape (IsCut)
open ClosureTag (Inside)
open MetricChart (Close)
open RelationalTail (mid)
open SignedOrderCore PairArithmetic

-- Only the given center is required to have shrinking local brackets.
def ThinAt (G : Graph) (a c : Value) (T : Point) :=
  ∀ k : Int, 0<k → ∃ l u, Band G a c T.L T.U l u ∧ ¬Sep k l u

def Law (G : Graph) (a c : Value) (T V : Point) :=
  ∀ l u, V.L l → V.U u → Band G a c T.L T.U l u

private theorem halves (p : le x y) : le x (mid x y) ∧ le (mid x y) y := by
  have l := scale x.pos (orderJoin (refl (x.v*y.d)) p)
  have r := scale y.pos (orderJoin p (refl (y.v*x.d)))
  have t (a : Int) : a+a=2*a := by
    change a+a=(1+1)*a
    rw [distributeLeft,Int.one_mul]
  rw [t (x.v*y.d)] at l
  rw [t (y.v*x.d)] at r
  unfold le
  dsimp only [mid]
  simp only [slide,timesComm,switch] at l r ⊢
  exact ⟨l,r⟩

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




theorem density (ac : le a c) (d : Dense G a c) (h : Inside a c T) :
    ThinAt G a c T ↔ ∃ V, Law G a c T V := by
  constructor
  · intro f
    have b : RationalDensity.InDomain a c T.L T.U := ⟨T.core,h⟩
    have s : Supply (values G a c T.L T.U) := by
      intro n
      obtain ⟨l,u,p,r⟩ := f _ (positive n)
      exact ⟨_,n,Nat.le_refl _,l,u,p,r,rfl⟩
    refine ⟨CutHost.value (CleanCut.cut s (RationalDensity.cauchy ac d b)),?_⟩
    rintro l u ⟨i,hi,m,x⟩ ⟨j,hj,n,y⟩
    have i' := mulPos (positive 1) hi
    have j' := mulPos (positive 1) hj
    obtain ⟨r,o⟩ := cofinal (2*i)
    obtain ⟨t,w⟩ := cofinal (2*j)
    let N := (m+n)+(r+t)
    obtain ⟨l',u',⟨p,q,tp,tq,e⟩,f'⟩ := f _ (positive N)
    have g : Band G a c T.L T.U l' u' := ⟨p,q,tp,tq,e⟩
    have v : Late (values G a c T.L T.U) N (mid l' u') := ⟨N,Nat.le_refl _,l',u',g,f',rfl⟩
    obtain ⟨z,z'⟩ := halves (RationalDensity.overlap ac d b g g)
    have a' : m+n≤N := Nat.le_add_right _ _
    have c' : r+t≤N := Nat.le_add_left _ _
    have li := x _ (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) a') v)
    have uj := y _ (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) a') v)
    have lo := RelationalTail.pos i' ((RelationalTail.split li l').resolve_right
      (fun bad => f' (promote i' (tri o (stageLe (Nat.le_trans (Nat.le_add_right _ _) c')))
        (CutMesh.right i' z' bad))))
    have up := RelationalTail.pos j' ((RelationalTail.split uj u').resolve_left
      (fun bad => f' (promote j' (tri w (stageLe (Nat.le_trans (Nat.le_add_left _ _) c')))
        (CutMesh.left j' z bad))))
    refine ⟨p,q,tp,tq,?_⟩
    intro x v ax xc px xq gv
    obtain ⟨z,t⟩ := e _ _ ax xc px xq gv
    exact ⟨weak (tt lo z),weak (tl t up)⟩
  rintro ⟨V,f⟩ k hk
  obtain ⟨_,l,u,h,g,t,_⟩ := ClosureTag.exists_estimate V hk
  exact ⟨l,u,f l u h g,t⟩

#print axioms density

-- Independently moving endpoints. Neither has to equal or straddle T.
-- A common preceding base Z is optional; exact additivity transfers
-- the same strict tests to differences of accumulated readings.
theorem strict (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c))
    (f : Law G a c T V) (vl : V.L l) (vu : V.U u) :
    ∃ p q, T.L p ∧ T.U q ∧ ∀ X Y, Span a c X Y → X.L p → Y.U q →
      Lower (rate G a c X Y) l ∧ Upper (rate G a c X Y) u ∧
      ∀ Z, Span a c Z X → Lower (secant G a c Z X Y) l ∧ Upper (secant G a c Z X Y) u := by
  obtain ⟨l',ll',vl'⟩ := V.core.left l vl
  obtain ⟨u',u'u,vu'⟩ := V.core.right u vu
  obtain ⟨p,q,tp,tq,b⟩ := f l' u' vl' vu'
  refine ⟨p,q,tp,tq,?_⟩
  intro X Y e xp yq
  obtain ⟨i,j⟩ := WindowRate.bracket (WindowRate.restriction s h e) b xp yq ll' u'u
  exact ⟨i,j,fun Z z => ⟨(WindowRate.transport s h e z l).1.mp i,
    (WindowRate.transport s h e z u).2.mp j⟩⟩

def Limit (G : Graph) (a c : Value) (T V : Point) :=
  ∀ k : Int, 0<k → ∃ m : Int, 0<m ∧
    ∀ X Y, Span a c X Y → Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
      Close k (guess V) (rate G a c X Y) ∧
      ∀ Z, Span a c Z X → Close k (guess V) (secant G a c Z X Y)

theorem limit (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c))
    (f : Law G a c T V) : Limit G a c T V := by
  intro k hk
  obtain ⟨l,u,vl,vu,b⟩ := MetricProbe.tight (RealGrid.supply V) (RealGrid.ready V).2 hk
  obtain ⟨p,q,tp,tq,e⟩ := strict s h f ((RealGrid.tests V l).1.mp vl) ((RealGrid.tests V u).2.mp vu)
  obtain ⟨m,hm,t⟩ := MetricChart.slack (RealGrid.supply T) (RealGrid.lower tp) (RealGrid.upper tq)
  refine ⟨m,hm,?_⟩
  intro X Y span x y
  obtain ⟨i,j,g⟩ := e X Y span ((RealGrid.tests X p).1.mp (t _ x).1)
    ((RealGrid.tests Y q).2.mp (t _ y).2)
  exact ⟨b _ i j,fun Z z => b _ (g Z z).1 (g Z z).2⟩


theorem adheres (ac : le a c) (d : Dense G a c) (b : Inside a c T) (f : Law G a c T V) :
    Adheres G a c T V := by
  intro p q l u tp tq vl vu
  obtain ⟨l',ll',hl⟩ := V.core.left _ vl
  obtain ⟨u',u'u,hu⟩ := V.core.right _ vu
  obtain ⟨r,s,tr,ts,t⟩ := f _ _ hl hu
  obtain ⟨x,ax,xc,px,xq,rx,xs⟩ := IntrinsicCharts.common ac T.core b.1 b.2 tp tq tr ts
  obtain ⟨i,pi,ri,ix⟩ : ∃ i, le p i ∧ le r i ∧ lt i x := by
    by_cases z : p.v*r.d<r.v*p.d
    · exact ⟨r,weak z,refl _,rx⟩
    exact ⟨p,refl _,order z,px⟩
  obtain ⟨j,jq,js,xj⟩ : ∃ j, le j q ∧ le j s ∧ lt x j := by
    by_cases z : q.v*s.d<s.v*q.d
    · exact ⟨q,refl _,weak z,xq⟩
    exact ⟨s,order z,refl _,xs⟩
  obtain ⟨y,v,ay,yc,iy,yj,g⟩ := d x i j ax xc ix xj
  obtain ⟨e,h⟩ := t _ _ ay yc (tl ri iy) (tt yj js) g
  exact ⟨y,v,ay,yc,g,tl pi iy,tt yj jq,tt ll' e,tl h u'u⟩

private theorem clash (f : Law G a c T V) (g : Adheres G a c T Z) (p : V.L x) (q : Z.U x) :
    False := by
  obtain ⟨_,u⟩ := V.right
  obtain ⟨_,l⟩ := Z.left
  obtain ⟨i,j,ti,tj,e⟩ := f _ _ p u
  obtain ⟨w,v,aw,wc,h,iw,wj,_,vx⟩ := g _ _ _ _ ti tj l q
  exact noLt (e _ _ aw wc iw wj h).1 vx

theorem unique (f : Law G a c T V) (g : Adheres G a c T Z) : CutHost.Same V Z := by
  intro p
  have e (x : Value) (l : Z.L x) (u : V.U x) : False := by
    obtain ⟨_,v⟩ := V.left
    obtain ⟨_,w⟩ := Z.right
    obtain ⟨i,j,ti,tj,t⟩ := f _ _ v u
    obtain ⟨r,s,ar,rc,h,ir,rj,xs,_⟩ := g _ _ _ _ ti tj l w
    exact noLt (t _ _ ar rc ir rj h).2 xs
  constructor
  · constructor
    · intro l
      obtain ⟨q,pq,h⟩ := V.core.left p l
      exact (Z.core.locate p q pq).resolve_right (clash f g h)
    intro l
    obtain ⟨q,pq,h⟩ := Z.core.left p l
    exact (V.core.locate p q pq).resolve_right (e q h)
  constructor
  · intro u
    obtain ⟨q,qp,h⟩ := V.core.right p u
    exact (Z.core.locate q p qp).resolve_left (fun z => e q z h)
  intro u
  obtain ⟨q,qp,h⟩ := Z.core.right p u
  exact (V.core.locate q p qp).resolve_left (fun z => clash f g z h)

theorem derivative (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c))
    (b : Inside a c T) (f : ThinAt G a c T) :
    ∃ V, Law G a c T V ∧ Adheres G a c T V ∧
      (∀ Z, Adheres G a c T Z → CutHost.Same V Z) ∧ Limit G a c T V := by
  obtain ⟨ac,d⟩ := OrdinaryTag.supply.mp s
  obtain ⟨V,e⟩ := (density (weak ac) d b).mp f
  exact ⟨V,e,adheres (weak ac) d b e,fun _ g => unique e g,limit s h e⟩

#print axioms strict
#print axioms limit
#print axioms adheres
#print axioms unique
#print axioms derivative
end WindowFTC
