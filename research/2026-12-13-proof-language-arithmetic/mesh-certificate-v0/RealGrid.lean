import ClosureTag
set_option autoImplicit false
namespace RealGrid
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

private theorem gapSep (h : lt x y) : Sep (x.d*y.d) x y := by
  have d := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at d
  exact d

private theorem promote (hi : 0<i) (e : i≤k) (h : Sep i x y) : Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)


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

-- Inside-bracket approximants include the exact rational whenever available.
def guess (X : Point) : Family := fun n => Estimate X (stage n)

theorem supply (X : Point) : Supply (guess X) := by
  intro n
  obtain ⟨x,h⟩ := ClosureTag.exists_estimate X (positive n)
  exact ⟨x,n,Nat.le_refl _,h⟩

theorem fixed (x : Value) (n : Nat) : Late (guess (rat x)) n x :=
  ⟨n,Nat.le_refl _,ClosureTag.estimate_rat x (positive n)⟩

theorem left (h : X.L p) : ∃ n, ∀ x, Late (guess X) n x → lt p x := by
  obtain ⟨q,t,f⟩ := X.core.left _ h
  obtain ⟨n,v⟩ := cofinal (p.d*q.d)
  refine ⟨n,?_⟩
  rintro x ⟨i,e,l,u,_,g,s,lx,_⟩
  by_cases b : p.v*x.d<x.v*p.d
  · exact b
  have r := promote (mulPos p.pos q.pos) (tri v (stageLe e)) (gapSep t)
  exact False.elim (s (CutMesh.left (positive i) (trans lx (order b))
    (CutMesh.right (positive i) (weak (CutAudit.separated X.core f g)) r)))

theorem right (h : X.U q) : ∃ n, ∀ x, Late (guess X) n x → lt x q := by
  obtain ⟨p,t,f⟩ := X.core.right _ h
  obtain ⟨n,v⟩ := cofinal (p.d*q.d)
  refine ⟨n,?_⟩
  rintro x ⟨i,e,l,u,g,_,s,_,xu⟩
  by_cases b : x.v*q.d<q.v*x.d
  · exact b
  have r := promote (mulPos p.pos q.pos) (tri v (stageLe e)) (gapSep t)
  exact False.elim (s (CutMesh.left (positive i) (weak (CutAudit.separated X.core g f))
    (CutMesh.right (positive i) (trans (order b) xu) r)))

theorem lower (h : X.L p) : Lower (guess X) p := by
  obtain ⟨q,t,f⟩ := X.core.left _ h
  obtain ⟨n,v⟩ := left f
  have i := mulPos p.pos q.pos
  exact ⟨_,i,n,fun x h => CutMesh.right i (weak (v x h)) (gapSep t)⟩

theorem upper (h : X.U q) : Upper (guess X) q := by
  obtain ⟨p,t,f⟩ := X.core.right _ h
  obtain ⟨n,v⟩ := right f
  have i := mulPos p.pos q.pos
  exact ⟨_,i,n,fun x h => CutMesh.left i (weak (v x h)) (gapSep t)⟩

theorem ready (X : Point) : Ready (guess X) := by
  obtain ⟨_,f⟩ := X.left
  obtain ⟨_,g⟩ := X.right
  exact ⟨supply X,CanonicalCut.consistent X.core f g (fun _ => lower) (fun _ => upper)⟩

theorem tests (X : Point) (p : Value) :
    (Lower (guess X) p ↔ X.L p) ∧ (Upper (guess X) p ↔ X.U p) := by
  obtain ⟨_,f⟩ := X.left
  obtain ⟨_,g⟩ := X.right
  exact CanonicalCut.exactness X.core f g (supply X) (fun _ => lower) (fun _ => upper) p

private theorem product (X V : Point) :
    Cauchy (RealLinear.product (guess X) (guess V)) :=
  RealLinear.compare (RealLinear.center _ _) (RealLinear.center _ _) (supply X) (ready X).2
    (supply V) (ready V).2 ⟨(ready X).2,(ready X).2⟩

private theorem asle {v w : Value} (h : AdjacentSplice.Same v w) : le v w := by
  unfold AdjacentSplice.Same at h
  unfold le
  rw [h]
  exact refl _

-- Independent rational boundary and ordinate readings. The weight is
-- the actual represented width times the actual completed ordinate.
def score (X Y V : Point) := scaled (guess X) (guess Y) (guess V)

theorem weight (X Y V : Point) : Ready (score X Y V) := by
  constructor
  · intro n
    obtain ⟨x,p⟩ := supply X n
    obtain ⟨y,q⟩ := supply Y n
    obtain ⟨v,r⟩ := supply V n
    exact ⟨_,n,Nat.le_refl _,x,y,v,p,q,r,rfl⟩
  intro k hk
  obtain ⟨n,h⟩ := PrimitiveIncrement.below (product Y V) (product X V) k hk
  refine ⟨n,?_⟩
  rintro v w ⟨i,e,x,y,t,f,g,r,rfl⟩ ⟨j,u,a,b,z,l,m,s,rfl⟩ bad
  exact h _ _ (PrimitiveIncrement.late.mpr ⟨_,_,⟨i,e,y,t,g,r,rfl⟩,⟨i,e,x,t,f,r,rfl⟩,rfl⟩)
    (PrimitiveIncrement.late.mpr ⟨_,_,⟨j,u,b,z,m,s,rfl⟩,⟨j,u,a,z,l,s,rfl⟩,rfl⟩)
    (CutMesh.left hk (asle (show AdjacentSplice.Same _ _ from (RealLinear.slope a b z).symm))
      (CutMesh.right hk (asle (RealLinear.slope x y t)) bad))

-- Outer witnesses for strict mesh, interior witnesses for positive width.
def Fine (k : Int) (X Y : Point) := ∃ p q, X.L p ∧ Y.U q ∧ ¬Sep k p q
def Tagged (X T Y : Point) := (∀ p, X.L p → T.L p) ∧ (∀ q, Y.U q → T.U q)

inductive Partition (G : Graph) (a c : Value) (k : Int) : Point → Point → Family → Prop where
  | leaf {X Y T V} : less X Y → Fine k X Y → Tagged X T Y → Adheres G a c T V →
      Partition G a c k X Y (score X Y V)
  | join {X Y Z S U} : Partition G a c k X Y S → Partition G a c k Y Z U →
      Partition G a c k X Z (pair S U)

theorem complete (h : Partition G a c k X Y S) : Ready S := by
  induction h with
  | leaf => exact weight _ _ _
  | join _ _ p q => exact ⟨PiecewiseMesh.supply.mpr ⟨p.1,q.1⟩,PiecewiseMesh.close p.2 q.2⟩

#print axioms supply
#print axioms fixed
#print axioms left
#print axioms right
#print axioms lower
#print axioms upper
#print axioms ready
#print axioms tests
#print axioms weight
#print axioms complete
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




-- For every finite represented partition and every depth, a common
-- rational representative can be chosen at each seam, preserving order.
-- The resulting sum is literally an admissible late value of the tree,
-- even though its definition allows independent seam approximations.
theorem synchronize (h : Partition G a c k X Y S) (hk : 0<k) (n : Nat) :
    ∃ m, ∀ x y, Late (guess X) m x → Late (guess Y) m y →
      ∃ v, Late S n v ∧ Block G a c k x y v := by
  induction h with
  | @leaf X Y T V ord fine tag g =>
    obtain ⟨z,xz,zy⟩ := ord
    obtain ⟨p,q,xp,yq,f⟩ := fine
    obtain ⟨i,a'⟩ := left xp
    obtain ⟨j,b'⟩ := right yq
    obtain ⟨r,d⟩ := right xz
    obtain ⟨s,e⟩ := left zy
    obtain ⟨_,l,u,vl,vu,narrow,_⟩ := ClosureTag.exists_estimate V (positive n)
    obtain ⟨t,w,at',tc,tw,pt,tq,lw,wu⟩ := g _ _ _ _ (tag.1 _ xp) (tag.2 _ yq) vl vu
    refine ⟨n+((i+j)+(r+s)),?_⟩
    intro x y hx hy
    have h₁ := Nat.le_trans (Nat.le_add_right (i+j) (r+s)) (Nat.le_add_left _ n)
    have h₂ := Nat.le_trans (Nat.le_add_left (r+s) (i+j)) (Nat.le_add_left _ n)
    have px := a' x (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) h₁) hx)
    have yq := b' y (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) h₁) hy)
    have xz := d x (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) h₂) hx)
    have zy := e y (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) h₂) hy)
    have xy := weak (tt xz (weak zy))
    have mesh : ¬Sep k x y := fun bad => f (CutMesh.left hk (weak px) (CutMesh.right hk (weak yq) bad))
    have w' : Late (guess V) n w := ⟨n,Nat.le_refl _,l,u,vl,vu,narrow,weak lw,weak wu⟩
    refine ⟨_,⟨n,Nat.le_refl _,x,y,w,lower_cutoff (Nat.le_add_right _ _) hx,
      lower_cutoff (Nat.le_add_right _ _) hy,w',rfl⟩,⟨.leaf xy mesh,.leaf ⟨t,at',tc,tw,?_⟩⟩⟩
    intro b xb by'
    exact ⟨fun bad => f (CutMesh.left hk (trans (weak px) xb) (CutMesh.right hk (weak tq) bad)),
      fun bad => f (CutMesh.left hk (weak pt) (CutMesh.right hk (trans by' (weak yq)) bad))⟩
  | @join X Y Z S U _ _ l r =>
    obtain ⟨i,p⟩ := l
    obtain ⟨j,q⟩ := r
    obtain ⟨y,f⟩ := supply Y (i+j)
    refine ⟨i+j,?_⟩
    intro x z hx hz
    obtain ⟨_,s,g⟩ := p x y (lower_cutoff (Nat.le_add_right _ _) hx) (lower_cutoff (Nat.le_add_right _ _) f)
    obtain ⟨_,t,h⟩ := q y z (lower_cutoff (Nat.le_add_left _ _) f) (lower_cutoff (Nat.le_add_left _ _) hz)
    exact ⟨_,assemble s t,FreeSeam.join g h⟩

theorem realize (h : Partition G a c (stage n) (rat a) (rat c) S) (m : Nat) :
    ∃ v, Late S m v ∧ base G a c n v := by
  obtain ⟨i,p⟩ := synchronize h (positive n) m
  exact p a c (fixed a i) (fixed c i)

theorem fine_rat (hk : 0<k) (xy : lt x y) (n : ¬Sep k x y) :
    Fine k (rat x) (rat y) := by
  have b := ((GaugeBalls.interval (t:=y) (x:=x) hk).mpr
    ⟨n,fun bad => noLt (weak xy) (RelationalTail.pos hk bad)⟩).1
  obtain ⟨p,g,px⟩ := (rat x).core.left _ b
  have py := tt px (weak xy)
  have re : ¬Sep k y y := fun bad => noLt (refl _) (RelationalTail.pos hk bad)
  have z := ((GaugeBalls.interval (t:=y) hk).mpr ⟨re,re⟩).2
  have n' := ((GaugeBalls.interval (t:=y) (x:=p) hk).mp ⟨g,tt py (weak z)⟩).1
  have v := ((GaugeBalls.interval (t:=p) (x:=y) hk).mpr
    ⟨fun bad => noLt (weak py) (RelationalTail.pos hk bad),n'⟩).2
  obtain ⟨q,t,yq⟩ := (rat y).core.right _ v
  have r : ¬Sep k p p := fun bad => noLt (refl _) (RelationalTail.pos hk bad)
  have low := ((GaugeBalls.interval (t:=p) hk).mpr ⟨r,r⟩).1
  exact ⟨p,q,px,yq,((GaugeBalls.interval (t:=p) (x:=q) hk).mp
    ⟨tt low (trans (weak py) (weak yq)),t⟩).2⟩

theorem embed (h : OrdinaryTag.Sum G k x y v) (hk : 0<k) (ax : le a x) (yc : le y c) :
    ∃ S, Partition G a c k (rat x) (rat y) S ∧ ∀ n, Late S n v := by
  induction h with
  | @leaf x y t w xy f xt ty g =>
    exact ⟨_,.leaf (T:=rat t) (V:=rat w) (CutHost.embed.mpr xy) (fine_rat hk xy f)
      ⟨fun _ p => tt p xt,fun _ q => tl ty q⟩
      (fun _ _ _ _ p q l u => ⟨t,w,trans ax xt,trans ty yc,g,p,q,l,u⟩),
      fun n => ⟨n,Nat.le_refl _,x,y,w,fixed x n,fixed y n,fixed w n,rfl⟩⟩
  | join p q l r =>
    obtain ⟨_,g,f⟩ := l ax (trans (weak (OrdinaryTag.positive_span q)) yc)
    obtain ⟨_,j,k⟩ := r (trans ax (weak (OrdinaryTag.positive_span p))) yc
    exact ⟨_,.join g j,fun n => assemble (f n) (k n)⟩

#print axioms synchronize
#print axioms realize
#print axioms fine_rat
#print axioms embed
end RealGrid
