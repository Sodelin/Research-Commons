import OrdinarySqueeze
set_option autoImplicit false
namespace ClosureTag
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

private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem asle (h : Same x y) : le x y := by
  unfold Same at h
  unfold le
  rw [h]
  exact refl _

open RelationalTail (lower_cutoff)
variable {v w : Value} {G : Graph} {n : Nat}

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

private theorem exchange (a b c d : Value) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc,←assoc b,sym b c,assoc c,←assoc]

private theorem error (p : 0<j) (g : ¬Sep j l u) : le u (add l (unit p)) := by
  have h := order (fun e => g (weak e))
  unfold le
  dsimp only [add,AdjacentSplice.plus,unit]
  rw [timesSub] at h
  have e := orderJoin h (refl (j*(l.v*u.d)))
  rw [Int.sub_eq_add_neg,asc,comm (-_),inverse,Int.add_zero] at e
  rw [distributeLeft,Int.one_mul]
  simp only [slide,timesComm,switch] at e ⊢
  rw [comm]
  exact e



open CutHost (Point rat)
variable {X Y : Point}

-- Relative graph closure by joint rational rectangles. This need not
-- be total, or single-valued, at completed arguments.
def Adheres (G : Graph) (a c : Value) (X Y : Point) :=
  ∀ p q l u, X.L p → X.U q → Y.L l → Y.U u →
    ∃ t v, le a t ∧ le t c ∧ G t v ∧ lt p t ∧ lt t q ∧ lt l v ∧ lt v u

def Inside (x y : Value) (X : Point) :=
  (∀ p, lt p x → X.L p) ∧ (∀ q, lt y q → X.U q)

def Estimate (Y : Point) (k : Int) (v : Value) :=
  ∃ l u, Y.L l ∧ Y.U u ∧ ¬Sep k l u ∧ le l v ∧ le v u

theorem exists_estimate (Y : Point) (hk : 0<k) : ∃ v, Estimate Y k v := by
  obtain ⟨_,p⟩ := Y.left
  obtain ⟨_,q⟩ := Y.right
  obtain ⟨l,u,h,g,t⟩ := CutMesh.narrow Y.core p q hk
  exact ⟨l,l,u,h,g,t,refl _,weak (CutAudit.separated Y.core h g)⟩

theorem estimate_rat (v : Value) (hk : 0<k) : Estimate (rat v) k v := by
  obtain ⟨_,l,u,h,g,t,_⟩ := exists_estimate (rat v) hk
  exact ⟨l,u,h,g,t,weak h,weak g⟩

-- Every completed tag with a bracket can be replaced locally by a
-- near-tag from G. The rational replacement is not required to be in-cell.
theorem replace (xy : lt x y) (hk : 0<k) (fine : ¬Sep k x y)
    (cx : Inside x y X) (w : Adheres G a c X Y) (e : Estimate Y k v) :
    ∃ t, Spot G a c k x y t ∧ Near k v t := by
  obtain ⟨l,u,h,g,n,lv,vu⟩ := e
  have re (t : Value) : ¬Sep k t t := fun bad => noLt (refl _) (RelationalTail.pos hk bad)
  have p := ((GaugeBalls.interval (t:=y) (x:=x) hk).mpr
    ⟨fine,fun bad => noLt (weak xy) (RelationalTail.pos hk bad)⟩).1
  have q := ((GaugeBalls.interval (t:=x) (x:=y) hk).mpr
    ⟨fun bad => noLt (weak xy) (RelationalTail.pos hk bad),fine⟩).2
  obtain ⟨r,t,ar,rc,f,pr,rq,lt',tu⟩ := w _ _ _ _ (cx.1 _ p) (cx.2 _ q) h g
  refine ⟨t,⟨r,ar,rc,f,?_⟩,fun bad => n (CutMesh.left hk lv (CutMesh.right hk (weak tu) bad)),
      fun bad => n (CutMesh.left hk (weak lt') (CutMesh.right hk vu bad))⟩
  intro z xz zy
  constructor
  · intro bad
    have d := CutMesh.left hk xz bad
    have b := ((GaugeBalls.interval (t:=x) hk).mpr ⟨re x,re x⟩).1
    exact ((GaugeBalls.interval (t:=x) (x:=r) hk).mp
      ⟨tt b (weak (RelationalTail.pos hk d)),rq⟩).2 d
  intro bad
  have d := CutMesh.right hk zy bad
  have b := ((GaugeBalls.interval (t:=y) hk).mpr ⟨re y,re y⟩).2
  exact ((GaugeBalls.interval (t:=y) (x:=r) hk).mp
    ⟨pr,tt (RelationalTail.pos hk d) (weak b)⟩).1 d

inductive Sum (G : Graph) (a c : Value) (k : Int) : Value → Value → Value → Prop where
  | leaf {x y X Y v} : lt x y → ¬Sep k x y → Inside x y X → Adheres G a c X Y →
      Estimate Y k v → Sum G a c k x y (area x y v)
  | join {x y z v w} : Sum G a c k x y v → Sum G a c k y z w → Sum G a c k x z (add v w)

def completed (G : Graph) (a c : Value) : Family := fun n => Sum G a c (stage n) a c

theorem positive_span (h : Sum G a c k x y v) : lt x y := by
  induction h with
  | leaf h _ _ _ _ => exact h
  | join _ _ p q => exact tt p (weak q)

theorem lift (h : OrdinaryTag.Sum G k x y v) (hk : 0<k) (ax : le a x) (yc : le y c) :
    Sum G a c k x y v := by
  induction h with
  | @leaf x y t w xy f xt ty g =>
    exact .leaf (X:=rat t) xy f ⟨fun _ p => tt p xt,fun _ q => tl ty q⟩
      (fun _ _ _ _ p q l u => ⟨t,w,trans ax xt,trans ty yc,g,p,q,l,u⟩) (estimate_rat w hk)
  | join p q l r =>
    exact .join (l ax (trans (weak (OrdinaryTag.positive_span q)) yc))
      (r (trans ax (weak (OrdinaryTag.positive_span p))) yc)

theorem rational (h : Late (ordinary G a c) n v) : Late (completed G a c) n v := by
  obtain ⟨i,f,t⟩ := h
  exact ⟨i,f,lift t (positive i) (refl _) (refl _)⟩

private theorem charge (xy : le x y) (hk : 0<k) (e : ¬Sep k v w) :
    le (area x y w) (add (area x y v) (area x y (unit hk))) :=
  trans (scaleLe xy (error hk e)) (asle (linear _ _ _ _))

private theorem merge {s t : Value} (hk : 0<k) (xy : le w (add v (area x y (unit hk))))
    (yz : le s (add t (area y z (unit hk)))) :
    le (add w s) (add (add v t) (area x z (unit hk))) := by
  apply trans (both xy yz)
  rw [exchange]
  exact monotone _ (asle (telescope _ _ _ _))

theorem transport (h : Sum G a c k x y v) (hk : 0<k) :
    ∃ w, Block G a c k x y w ∧ le v (add w (area x y (unit hk))) ∧
      le w (add v (area x y (unit hk))) := by
  induction h with
  | leaf xy f cx d e =>
    obtain ⟨_,s,i,j⟩ := replace xy hk f cx d e
    exact ⟨_,⟨.leaf (weak xy) f,.leaf s⟩,charge (weak xy) hk j,charge (weak xy) hk i⟩
  | join _ _ left right =>
    obtain ⟨_,p,i,j⟩ := left
    obtain ⟨_,q,l,r⟩ := right
    exact ⟨_,FreeSeam.join p q,merge hk i l,merge hk j r⟩

#print axioms exists_estimate
#print axioms estimate_rat
#print axioms replace
#print axioms positive_span
#print axioms lift
#print axioms rational
#print axioms transport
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



theorem approximate (hj : 0<j) (n : Nat) :
    ∃ i, ∀ v, Late (completed G a c) i v → ∃ w, Late (base G a c) n w ∧ Near j v w := by
  obtain ⟨m,t⟩ := cofinal (j*delta c a+1)
  refine ⟨m+n,?_⟩
  rintro v ⟨i,e,q⟩
  obtain ⟨w,z,p,r⟩ := transport q (positive i)
  have h := scale (positive i) (show 1≤c.d*a.d from mulPos c.pos a.pos)
  rw [timesComm _ 1,Int.one_mul] at h
  have f : j*delta c a<stage i*(c.d*a.d) :=
    tri t (tri (stageLe (Nat.le_trans (Nat.le_add_right _ _) e)) h)
  exact ⟨w,⟨i,Nat.le_trans (Nat.le_add_left _ _) e,z⟩,
    GaugeLedger.small hj (positive i) f r,GaugeLedger.small hj (positive i) f p⟩

theorem supply : Supply (completed G a c) ↔ Supply (ordinary G a c) := by
  constructor
  · intro s
    obtain ⟨_,_,_,h⟩ := s 0
    apply OrdinarySqueeze.supplied (positive_span h)
    intro n
    obtain ⟨i,p⟩ := approximate (G:=G) (a:=a) (c:=c) (positive 0) n
    obtain ⟨v,f⟩ := s i
    obtain ⟨w,g,_⟩ := p v f
    exact ⟨w,g⟩
  intro s n
  obtain ⟨v,h⟩ := s n
  exact ⟨v,rational h⟩

theorem cauchy (s : Supply (ordinary G a c)) :
    Cauchy (completed G a c) ↔ Cauchy (ordinary G a c) := by
  constructor
  · intro e j hj
    obtain ⟨n,t⟩ := e j hj
    exact ⟨n,fun x y hx hy => t x y (rational hx) (rational hy)⟩
  intro c' k hk
  have d := OrdinarySqueeze.near_cauchy s c'
  have h := mulPos (positive 1) hk
  have i := mulPos (positive 1) h
  obtain ⟨n,t⟩ := d _ i
  obtain ⟨r,p⟩ := approximate (G:=G) (a:=a) (c:=c) i n
  obtain ⟨f,g⟩ := approximate (G:=G) (a:=a) (c:=c) h n
  refine ⟨r+f,?_⟩
  intro x y hx hy bad
  obtain ⟨z,bz,_,zx⟩ := p x (lower_cutoff (Nat.le_add_right _ _) hx)
  obtain ⟨v,bv,yv,_⟩ := g y (lower_cutoff (Nat.le_add_left _ _) hy)
  exact t z v bz bv ((RelationalTail.split
    ((RelationalTail.split bad v).resolve_left yv) z).resolve_right zx)

open CutShape (IsCut)
theorem criterion :
    (Supply (completed G a c) ∧ IsCut (completed G a c)) ↔
    (Supply (ordinary G a c) ∧ IsCut (ordinary G a c)) := by
  constructor
  · rintro ⟨s,c'⟩
    have t := supply.mp s
    exact ⟨t,CleanCut.cut t ((cauchy t).mp (MixedCriterion.law c'))⟩
  rintro ⟨s,c'⟩
  have t := supply.mpr s
  exact ⟨t,CleanCut.cut t ((cauchy s).mpr (MixedCriterion.law c'))⟩

theorem tests (ac : lt a c) (d : Dense G a c) (e : Box G a c l u) (p : Value) :
    (Lower (completed G a c) p ↔ Lower (ordinary G a c) p) ∧
    (Upper (completed G a c) p ↔ Upper (ordinary G a c) p) := by
  obtain ⟨r,t⟩ := OrdinarySqueeze.tests ac d e p
  constructor
  · constructor
    · rintro ⟨k,hk,n,f⟩
      exact ⟨k,hk,n,fun x hx => f x (rational hx)⟩
    intro g
    obtain ⟨k,hk,n,f⟩ := r.mp g
    have i := mulPos (positive 1) hk
    obtain ⟨m,o⟩ := approximate (G:=G) (a:=a) (c:=c) i n
    refine ⟨_,i,m,?_⟩
    intro x hx
    obtain ⟨w,h,j,_⟩ := o x hx
    exact (RelationalTail.split (f w h) x).resolve_right j
  constructor
  · rintro ⟨k,hk,n,f⟩
    exact ⟨k,hk,n,fun x hx => f x (rational hx)⟩
  intro g
  obtain ⟨k,hk,n,f⟩ := t.mp g
  have i := mulPos (positive 1) hk
  obtain ⟨m,o⟩ := approximate (G:=G) (a:=a) (c:=c) i n
  refine ⟨_,i,m,?_⟩
  intro x hx
  obtain ⟨w,h,_,j⟩ := o x hx
  exact (RelationalTail.split (f w h) x).resolve_left j

theorem agreement (s : Supply (ordinary G a c)) (h : IsCut (ordinary G a c)) (p : Value) :
    (Lower (completed G a c) p ↔ Lower (ordinary G a c) p) ∧
    (Upper (completed G a c) p ↔ Upper (ordinary G a c) p) := by
  obtain ⟨ac,d⟩ := OrdinaryTag.supply.mp s
  obtain ⟨_,_,e⟩ := OrdinaryTag.bounded s (MixedCriterion.law h)
  exact tests ac d e p

#print axioms approximate
#print axioms supply
#print axioms cauchy
#print axioms criterion
#print axioms tests
#print axioms agreement
end ClosureTag
