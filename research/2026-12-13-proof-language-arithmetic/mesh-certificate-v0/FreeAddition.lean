import FreeSeam
set_option autoImplicit false
namespace FreeAddition
open FreeSeam
open AdjacentSplice (delta)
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


variable {G H : Graph} {m : Int}

open RelationalTail (Sep)
private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)


open PiecewiseMesh (pair assemble)
open RelationalTail (lower_cutoff)
open CutShape (IsCut)

private theorem combine {P Q : Nat → Prop}
    (p : ∃ n, ∀ i, n≤i → P i) (q : ∃ n, ∀ i, n≤i → Q i) :
    ∃ n, ∀ i, n≤i → P i ∧ Q i := by
  obtain ⟨n,h⟩ := p
  obtain ⟨m,t⟩ := q
  exact ⟨n+m,fun i e => ⟨h i (Nat.le_trans (Nat.le_add_right _ _) e),
    t i (Nat.le_trans (Nat.le_add_left _ _) e)⟩⟩

private theorem ceiling (k : Int) : ∃ n, ∀ i, n≤i → k≤stage i := by
  obtain ⟨n,e⟩ := cofinal k
  exact ⟨n,fun i h => tri e (stageLe h)⟩

theorem approximate (ab : lt a b) (bc : lt b c) (d : Dense G a b) (e : Dense H b c)
    (w : Local (glue b G H) a b c l u m) (hm : 0<m) (hj : 0<j) (n : Nat) :
    ∃ i, ∀ v, Late (base (glue b G H) a c) i v →
      ∃ t, Late (pair (base G a b) (base H b c)) n t ∧ Near j v t := by
  obtain ⟨i,p⟩ := combine (combine (ceiling (a.d*b.d)) (ceiling (b.d*c.d)))
    (combine (ceiling (2*m)) (combine (ceiling (2*(2*m)+1)) (ceiling (2*(j*delta u l)+1))))
  refine ⟨n+i,?_⟩
  rintro v ⟨k,t,h⟩
  obtain ⟨⟨r,s⟩,g,f,o⟩ := p k (Nat.le_trans (Nat.le_add_left _ _) t)
  obtain ⟨x,y,l',u',near⟩ := retag ab bc d e w hm hj r s g f o h
  have nk := Nat.le_trans (Nat.le_add_right _ _) t
  exact ⟨_,assemble ⟨k,nk,l'⟩ ⟨k,nk,u'⟩,near⟩

theorem exact (ab : le a b) (bc : le b c) (d : Dense G a b) (e : Dense H b c) :
    Exact (base G a b) (base H b c) (base (glue b G H) a c) := by
  intro n
  obtain ⟨p⟩ := StepMesh.supply ab (stage n)
  obtain ⟨q⟩ := StepMesh.supply bc (stage n)
  obtain ⟨x,u⟩ := readable d (positive n) (refl _) (refl _) p
  obtain ⟨y,v⟩ := readable e (positive n) (refl _) (refl _) q
  exact ⟨x,y,⟨n,Nat.le_refl _,p,u⟩,⟨n,Nat.le_refl _,q,v⟩,⟨n,Nat.le_refl _,
    join (embedL bc ⟨p,u⟩) (embedR ab ⟨q,v⟩)⟩⟩

theorem integral (ab : lt a b) (bc : lt b c) (d : Dense G a b) (e : Dense H b c)
    (w : Local (glue b G H) a b c l u m) (hm : 0<m)
    (p : Cauchy (base G a b)) (q : Cauchy (base H b c)) :
    Supply (base (glue b G H) a c) ∧ Cauchy (base (glue b G H) a c) ∧
    IsCut (base (glue b G H) a c) ∧
    PlusCuts (base G a b) (base H b c) (base (glue b G H) a c) := by
  have whole : Cauchy (base (glue b G H) a c) := by
    intro k hk
    have h := mulPos (positive 1) hk
    have i := mulPos (positive 1) h
    obtain ⟨n,t⟩ := PiecewiseMesh.close p q _ i
    obtain ⟨r,s⟩ := approximate ab bc d e w hm i n
    obtain ⟨f,g⟩ := approximate ab bc d e w hm h n
    refine ⟨r+f,?_⟩
    intro x y hx hy bad
    obtain ⟨z,bz,_,zx⟩ := s x (lower_cutoff (Nat.le_add_right _ _) hx)
    obtain ⟨v,bv,yv,_⟩ := g y (lower_cutoff (Nat.le_add_left _ _) hy)
    exact t z v bz bv ((RelationalTail.split
      ((RelationalTail.split bad v).resolve_left yv) z).resolve_right zx)
  obtain ⟨_,_,s,r⟩ := PureSeam.exact_cuts (exact (weak ab) (weak bc) d e) p q whole
  exact ⟨s,whole,CleanCut.cut s whole,r⟩

#print axioms approximate
#print axioms exact
#print axioms integral
private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


theorem endpoint (ab : le a b) (bc : le b c) (d : Dense G a c) (u : Uniform G a c) :
    ∃ l v m, 0<m ∧ Local G a b c l v m := by
  obtain ⟨j,hj,f⟩ := u 1 (positive 0)
  have h := mulPos (positive 1) hj
  have n : ¬Sep (2*j) b b := fun bad => noLt (refl _) (RelationalTail.pos h bad)
  obtain ⟨lb,br⟩ := (GaugeBalls.interval (t:=b) h).mpr ⟨n,n⟩
  obtain ⟨y,w,ay,yc,ly,yr,g⟩ := d b _ _ ab bc lb br
  obtain ⟨yb,by'⟩ := (GaugeBalls.interval (t:=b) h).mp ⟨ly,yr⟩
  refine ⟨low w 1 (positive 0),high w 1 (positive 0),_,h,?_⟩
  rintro t v at' tc e ⟨bt,tb⟩
  have near : Near j t y := ⟨fun bad => (RelationalTail.split bad b).elim tb by',
    fun bad => (RelationalTail.split bad b).elim yb bt⟩
  obtain ⟨p,q⟩ := (GaugeBalls.interval (t:=w) (positive 0)).mpr (f t y v w at' tc ay yc e g near)
  exact ⟨weak p,weak q⟩

private theorem bigger (p q : Value) : ∃ r, le p r ∧ le q r := by
  by_cases h : p.v*q.d<q.v*p.d
  · exact ⟨q,weak h,refl _⟩
  exact ⟨p,refl _,order h⟩

theorem local_box (ab : le a b) (bc : le b c) (d : Dense G a b) (e : Dense H b c)
    (p : Uniform G a b) (q : Uniform H b c) :
    ∃ l u m, 0<m ∧ Local (glue b G H) a b c l u m := by
  obtain ⟨r,s,i,hi,w⟩ := endpoint ab (refl _) d p
  obtain ⟨x,y,j,hj,v⟩ := endpoint (refl _) bc e q
  obtain ⟨l,lr,lx,_⟩ := BoundedSeam.smaller r x
  obtain ⟨u,su,yu⟩ := bigger s y
  have choose : ∃ m, i≤m ∧ j≤m := by
    by_cases h : i<j
    · exact ⟨j,weak h,refl _⟩
    exact ⟨i,refl _,order h⟩
  obtain ⟨m,im,jm⟩ := choose
  refine ⟨l,u,m,tri hi im,?_⟩
  rintro t z at' tc (⟨tb,g⟩|⟨bt,g⟩) ⟨n,o⟩
  · obtain ⟨f,h⟩ := w t z at' tb g
      ⟨fun bad => n (promote hi im bad),fun bad => o (promote hi im bad)⟩
    exact ⟨trans lr f,trans h su⟩
  obtain ⟨f,h⟩ := v t z bt tc g
    ⟨fun bad => n (promote hj jm bad),fun bad => o (promote hj jm bad)⟩
  exact ⟨trans lx f,trans h yu⟩

-- The two one-sided uniform laws may have unrelated moduli and limits;
-- neither graph need contain an exact seam tag.
theorem continuous (ab : lt a b) (bc : lt b c) (d : Dense G a b) (e : Dense H b c)
    (p : Uniform G a b) (q : Uniform H b c) :
    Supply (base (glue b G H) a c) ∧ Cauchy (base (glue b G H) a c) ∧
    IsCut (base (glue b G H) a c) ∧
    PlusCuts (base G a b) (base H b c) (base (glue b G H) a c) := by
  obtain ⟨_,_,_,hm,w⟩ := local_box (weak ab) (weak bc) d e p q
  exact integral ab bc d e w hm (cauchy (weak ab) p) (cauchy (weak bc) q)

#print axioms endpoint
#print axioms local_box
#print axioms continuous
end FreeAddition
