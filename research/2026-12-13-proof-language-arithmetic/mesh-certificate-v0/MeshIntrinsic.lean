import SegmentMesh
set_option autoImplicit false
namespace MeshIntrinsic
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Sep Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open AdjacentSplice (delta)
open EndpointMotion (add)
open CompletedGauge (Division cousin)
open CutAudit (lt Core)
open RationalDensity (Graph Dense Uniform assignment)
open IntrinsicGauge (Gauge Cover Sum Low High)
open StepMesh (Grid)
open MixedMesh (Read base stage)
open GaugeBar (Bar)
variable {a b x y z l u p q r s : Value} {j k : Int} {A : Gauge} {G : Graph}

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




private theorem lower {L : Value → Prop} (f : L p) (g : L q) :
    ∃ x, L x ∧ le p x ∧ le q x := by
  by_cases h : p.v*q.d<q.v*p.d
  · exact ⟨_,g,weak h,refl _⟩
  exact ⟨_,f,refl _,order h⟩

private theorem upper {U : Value → Prop} (f : U p) (g : U q) :
    ∃ x, U x ∧ le x p ∧ le x q := by
  by_cases h : p.v*q.d<q.v*p.d
  · exact ⟨_,f,refl _,weak h⟩
  exact ⟨_,g,order h,refl _⟩

def Coupled (G : Graph) (A : Gauge) (a b : Value) (j k : Int) (x y : Value) :=
  ∃ g : Grid k x y, ∃ l z u, Read G a b g z ∧ Sum A a b j x y l u ∧ le l z ∧ le z u

-- No uniform continuity or assumed integrability here. The bracket
-- of each admitted patch forces graph values locally by assignment.
theorem coupled (ab : le a b) (bar : Bar a b) (d : Dense G a b)
    (f : Cover (assignment G a b) a b A) (hj : 0<j) (hk : 0<k) :
    Coupled G A a b j k a b := by
  have local' : Division (Coupled G A a b j k) a b := by
    apply cousin ab hj bar
    intro L U c lo hi
    obtain ⟨p,q,l,u,tag,lp,uq,Y,dY,_,_,yl,yu⟩ := f.1 L U c lo hi
    obtain ⟨l',_,⟨m,n,lm,un,v⟩,ll⟩ := (dY l).1.mp yl
    obtain ⟨_,u',⟨r,s,lr,us,w⟩,uu⟩ := (dY u).2.mp yu
    obtain ⟨z,t,lz,ut,short⟩ := CutMesh.narrow c lp uq hk
    obtain ⟨a₁,la₁,pa,ma⟩ := lower lp lm
    obtain ⟨a₂,la₂,ra,za⟩ := lower lr lz
    obtain ⟨a₃,la₃,a₁₃,a₂₃⟩ := lower la₁ la₂
    obtain ⟨b₁,ub₁,bq,bn⟩ := upper uq un
    obtain ⟨b₂,ub₂,bs,bt⟩ := upper us ut
    obtain ⟨b₃,ub₃,b₃₁,b₃₂⟩ := upper ub₁ ub₂
    refine ⟨a₃,b₃,la₃,ub₃,?_⟩
    intro x y ax xy yb ex yg nx ny sj
    have zx := weak (tl (trans za a₂₃) ex)
    have yt := weak (tt yg (trans b₃₂ bt))
    have fine : ¬Sep k x y := fun bad => short (CutMesh.left hk zx (CutMesh.right hk yt bad))
    obtain ⟨h,e,ah,hb,eh,hg,o⟩ := d x a₃ b₃ ax (trans xy yb) ex (tl xy yg)
    have zh := weak (tl (trans za a₂₃) eh)
    have ht := weak (tt hg (trans b₃₂ bt))
    have low := (v h e ah hb (tl (trans ma a₁₃) eh) (tt hg (trans b₃₁ bn)) o).1
    have high := (w h e ah hb (tl (trans ra a₂₃) eh) (tt hg (trans b₃₂ bs)) o).2
    refine ⟨.leaf xy fine,_,area x y e,_,.leaf ⟨h,ah,hb,o,?_⟩,
      .leaf ax xy yb sj c lo hi tag (tl (trans pa a₁₃) ex) (tt yg (trans b₃₁ bq)) nx ny,
      scaleLe xy (trans (weak ll) low),scaleLe xy (trans high (weak uu))⟩
    intro t' xt ty
    exact ⟨fun bad => short (CutMesh.left hk (trans zx xt) (CutMesh.right hk ht bad)),
      fun bad => short (CutMesh.left hk zh (CutMesh.right hk (trans ty yt) bad))⟩
  have join {x y : Value} (h : Division (Coupled G A a b j k) x y) :
      Coupled G A a b j k x y := by
    induction h with
    | leaf t => exact t
    | split _ _ left right =>
      obtain ⟨_,_,_,_,i,m,p,r⟩ := left
      obtain ⟨_,_,_,_,o,n,q,t⟩ := right
      exact ⟨_,_,_,_,.join i o,.join m n,both p q,both r t⟩
  exact join local'
#print axioms coupled

theorem exclude_upper (ab : le a b) (bar : Bar a b) (d : Dense G a b)
    (h : Low (assignment G a b) a b p) (q' : Upper (base G a b) q) : lt p q := by
  obtain ⟨r,pr,A,j,hj,f,e⟩ := h
  obtain ⟨k,hk,n,w⟩ := q'
  obtain ⟨g,l,z,u,read,ledger,lz,_⟩ := coupled ab bar d f hj (positive n)
  have t := RelationalTail.pos hk (w z ⟨n,Nat.le_refl _,g,read⟩)
  exact tt pr (trans (e _ _ ledger) (trans lz (weak t)))

theorem exclude_lower (ab : le a b) (bar : Bar a b) (d : Dense G a b)
    (h : High (assignment G a b) a b q) (p' : Lower (base G a b) p) : lt p q := by
  obtain ⟨r,rq,A,j,hj,f,e⟩ := h
  obtain ⟨k,hk,n,w⟩ := p'
  obtain ⟨g,l,z,u,read,ledger,_,zu⟩ := coupled ab bar d f hj (positive n)
  have t := RelationalTail.pos hk (w z ⟨n,Nat.le_refl _,g,read⟩)
  exact tl (trans (weak t) (trans zu (e _ _ ledger))) rq

-- Conditional agreement only needs located intrinsic tests and a
-- Cauchy base. No assumed identification of the two integrals.
theorem agree (ab : le a b) (bar : Bar a b) (d : Dense G a b)
    (c : Cauchy (base G a b))
    (located : ∀ p q, lt p q → Low (assignment G a b) a b p ∨ High (assignment G a b) a b q)
    (x : Value) :
    (Lower (base G a b) x ↔ Low (assignment G a b) a b x) ∧
    (Upper (base G a b) x ↔ High (assignment G a b) a b x) := by
  have supply : Supply (base G a b) := by
    intro n
    obtain ⟨g⟩ := StepMesh.supply ab (stage n)
    obtain ⟨z,h⟩ := MixedMesh.readable d (positive n) (refl _) (refl _) g
    exact ⟨z,n,Nat.le_refl _,g,h⟩
  have cg := MetricChart.core supply c
  constructor
  · constructor
    · intro h
      obtain ⟨y,t,f⟩ := cg.left _ h
      exact (located _ _ t).resolve_right (fun e => noLt (refl _) (exclude_lower ab bar d e f))
    rintro ⟨r,xr,H⟩
    obtain ⟨y,xy,yr⟩ := (CutHost.rat r).core.left x xr
    exact (cg.locate x y xy).resolve_right (fun e =>
      noLt (refl _) (exclude_upper ab bar d (p:=y) ⟨r,yr,H⟩ e))
  constructor
  · intro h
    obtain ⟨y,t,f⟩ := cg.right _ h
    exact (located _ _ t).resolve_left (fun e => noLt (refl _) (exclude_upper ab bar d e f))
  rintro ⟨r,rx,H⟩
  obtain ⟨y,yx,ry⟩ := (CutHost.rat r).core.right x rx
  exact (cg.locate y x yx).resolve_left (fun e =>
    noLt (refl _) (exclude_lower ab bar d (q:=y) ⟨r,ry,H⟩ e))

theorem tests (ab : le a b) (bar : Bar a b) (d : Dense G a b) (u : Uniform G a b)
    (x : Value) :
    (Lower (base G a b) x ↔ Low (assignment G a b) a b x) ∧
    (Upper (base G a b) x ↔ High (assignment G a b) a b x) := by
  have thin := RationalDensity.thin ab d u
  have charts := IntrinsicCharts.charts (RationalDensity.pointwise ab d thin)
  have cut := IntrinsicCharts.integrable ab bar (RationalDensity.ordered G a b) charts
  exact agree ab bar d (MixedMesh.cauchy ab u) cut.1.locate x

#print axioms exclude_upper
#print axioms exclude_lower
#print axioms agree
#print axioms tests

open SegmentFTC (Field Hits proj regular dense)
open SegmentMesh (graph sums)
open PlanarFTC (Vector)

-- These are the actual oriented contour sums, not substitutions
-- by two independently chosen coordinate meshes.
theorem segment {F : Field} {p v : Vector}
    (ab : le a b) (bar : Bar a b) (d : Hits F p v a b)
    (f : Uniform (proj F p v Prod.fst) a b) (g : Uniform (proj F p v Prod.snd) a b)
    (s : Int) (i : Bool) (x : Value) :
    let D := assignment (graph s F p v i) a b
    (Lower (sums s F p v a b i) x ↔ Low D a b x) ∧
    (Upper (sums s F p v a b i) x ↔ High D a b x) := by
  have h : Uniform (graph s F p v i) a b := by
    cases i
    · exact (regular s f g).2
    exact (regular s f g).1
  have u := SegmentMesh.tests s F p v a b i x
  have t := tests ab bar (dense d _) h x
  exact ⟨u.1.trans t.1,u.2.trans t.2⟩

#print axioms segment
end MeshIntrinsic
