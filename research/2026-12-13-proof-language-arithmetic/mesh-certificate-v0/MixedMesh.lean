import StepMesh
import RationalUniform
set_option autoImplicit false
namespace MixedMesh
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

variable {L U : Value → Prop}

variable {G : Graph} {m : Int} {v w : Value} {F : Step a c}

-- A tag strictly inside a positive-width cell is sufficient, but not
-- required: rational graph data near every point of that cell also work.
def Spot (G : Graph) (a c : Value) (k : Int) (x y v : Value) :=
  ∃ t, le a t ∧ le t c ∧ G t v ∧ ∀ p, le x p → le p y → Near k p t

inductive Read (G : Graph) (a c : Value) : {x y : Value} → Grid k x y → Value → Prop where
  | leaf {x y v : Value} {h : le x y} {e : ¬Sep k x y} :
      Spot G a c k x y v → Read G a c (Grid.leaf h e) (area x y v)
  | join {x y z l u : Value} {g : Grid k x y} {t : Grid k y z} :
      Read G a c g l → Read G a c t u → Read G a c (Grid.join g t) (add l u)

theorem inside (hk : 0<k) (ax : le a x) (xt : le x z) (ty : le z y) (yc : le y c)
    (h : G z v) (fine : ¬Sep k x y) : Spot G a c k x y v :=
  ⟨z,trans ax xt,trans ty yc,h,fun _ xp py => ⟨
    fun bad => fine (CutMesh.left hk xp (CutMesh.right hk ty bad)),
    fun bad => fine (CutMesh.left hk xt (CutMesh.right hk py bad))⟩⟩

theorem readable (d : Dense G a c) (hk : 0<k) (ax : le a x) (yc : le y c)
    (grid : Grid k x y) : ∃ v, Read G a c grid v := by
  induction grid with
  | @leaf x y xy fine =>
    have re (t : Value) : ¬Sep k t t := fun h => noLt (refl _) (RelationalTail.pos hk h)
    have lx := ((GaugeBalls.interval (t:=y) (x:=x) hk).mpr
      ⟨fine,fun bad => noLt xy (RelationalTail.pos hk bad)⟩).1
    have hx := ((GaugeBalls.interval (t:=x) hk).mpr ⟨re x,re x⟩).2
    obtain ⟨t,v,at',tc,lt',th,gv⟩ := d x _ _ ax (trans xy yc) lx hx
    refine ⟨_,.leaf (v:=v) ⟨t,at',tc,gv,?_⟩⟩
    intro p xp py
    constructor
    · intro bad
      have q := CutMesh.left hk xp bad
      have e := tl (refl _) (show lt x t from RelationalTail.pos hk q)
      have f := ((GaugeBalls.interval (t:=x) hk).mpr ⟨re x,re x⟩).1
      exact ((GaugeBalls.interval (t:=x) (x:=t) hk).mp ⟨tt f (weak e),th⟩).2 q
    intro bad
    have q := CutMesh.right hk py bad
    have e := RelationalTail.pos hk q
    have f := ((GaugeBalls.interval (t:=y) hk).mpr ⟨re y,re y⟩).2
    exact ((GaugeBalls.interval (t:=y) (x:=t) hk).mp ⟨lt',tt e (weak f)⟩).1 q
  | @join x y z i j left right =>
    obtain ⟨_,l⟩ := left ax (trans (ordered j) yc)
    obtain ⟨_,r⟩ := right (trans ax (ordered i)) yc
    exact ⟨_,.join l r⟩

#print axioms inside
#print axioms readable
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


def Nearby (G : Graph) (a c : Value) (m : Int) (p v : Value) :=
  ∃ t, le a t ∧ le t c ∧ G t v ∧ Near (2*m) p t

def Raised (G : Graph) (a c : Value) (m : Int) (hj : 0<j) (p w : Value) :=
  ∃ v, Nearby G a c m p v ∧ w=add v (unit hj)

theorem trace {grid : Grid k x y} (e : Read G a c grid v) (hm : 0<m) (f : 2*m≤k) (hj : 0<j) :
    Trace (Nearby G a c m) x y v ∧
      ∃ u, Trace (Raised G a c m hj) x y u ∧ le u (add v (area x y (unit hj))) := by
  induction e with
  | @leaf x y z xy fine h =>
    obtain ⟨t,at',tc,gt,close⟩ := h
    have small {p q : Value} (h : ¬Sep k p q) : ¬Sep (2*m) p q :=
      fun bad => h (tri bad (rightScale ((gap _ _).mp
        (RelationalTail.pos (mulPos (positive 1) hm) bad)) f))
    have link : ∀ p, le x p → le p y → Nearby G a c m p z :=
      fun p xp py => ⟨t,at',tc,gt,small (close p xp py).1,small (close p xp py).2⟩
    exact ⟨.leaf xy link,_,.leaf xy (fun p r s => ⟨z,link p r s,rfl⟩),asle (linear _ _ _ _)⟩
  | join _ _ left right =>
    obtain ⟨i,_,l,f⟩ := left
    obtain ⟨h,_,u,g⟩ := right
    refine ⟨.join i h,_,.join l u,trans (both f g) ?_⟩
    rw [exchange]
    exact monotone _ (asle (telescope _ _ _ _))

theorem uniform (ac : le a c) (h : Uniform G a c) (hj : 0<j) :
    ∃ M : Int, 0<M ∧ ∀ i k, M≤i → M≤k → ∀ (p : Grid i a c) (q : Grid k a c) v w,
      Read G a c p v → Read G a c q w → ¬Sep j w v := by
  let t := j*delta c a
  have ht : 0<t+1 := by
    have e := orderJoin ac (refl (-(a.v*c.d)))
    rw [inverse] at e
    have d := scale hj e
    rw [timesComm j 0,zeroTimes] at d
    exact weakStrict d (show t<t+1 from refl _)
  have goal : t<(t+1)*(c.d*a.d) := by
    have d := scale ht (show 1≤c.d*a.d from mulPos c.pos a.pos)
    rw [timesComm _ 1,Int.one_mul] at d
    exact d
  obtain ⟨m,hm,near⟩ := h _ ht
  refine ⟨2*m,mulPos (positive 1) hm,?_⟩
  intro i k fi fk p q v w e f
  have cross : ∀ x l u, Nearby G a c m x l → Raised G a c m ht x u → le l u := by
    rintro x l u ⟨z,az,zc,g,e',f'⟩ ⟨r,⟨y,ay,yc,b,h',i'⟩,rfl⟩
    have tight : Near m z y := ⟨fun bad => (RelationalTail.split bad x).elim f' h',
      fun bad => (RelationalTail.split bad x).elim i' e'⟩
    exact error ht (near z y l r az zc ay yc g b tight).2
  have l := (trace e hm fi ht).1
  obtain ⟨_,u,bound⟩ := (trace f hm fk ht).2
  exact GaugeLedger.small hj ht goal (trans (compare cross l u) bound)

#print axioms trace
#print axioms uniform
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



def stage (n : Nat) := Int.ofNat n+1

def base (G : Graph) (a c : Value) : Family :=
  fun n x => ∃ g : Grid (stage n) a c, Read G a c g x

def jumps (F : Step a c) : Family :=
  fun n x => ∃ g : Grid (stage n) a c, Sample g F x

def mixed (G : Graph) (F : Step a c) : Family :=
  fun n z => ∃ g : Grid (stage n) a c, ∃ x y, Read G a c g x ∧ Sample g F y ∧ z=add x y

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

theorem shared (ac : le a c) (d : Dense G a c) (F : Step a c) :
    Exact (base G a c) (jumps F) (mixed G F) := by
  intro n
  obtain ⟨g⟩ := StepMesh.supply ac (stage n)
  obtain ⟨x,p⟩ := readable d (positive n) (refl _) (refl _) g
  obtain ⟨y,q⟩ := StepMesh.supplied g F
  exact ⟨x,y,⟨n,Nat.le_refl _,g,p⟩,⟨n,Nat.le_refl _,g,q⟩,⟨n,Nat.le_refl _,g,x,y,p,q,rfl⟩⟩

theorem cauchy (ac : le a c) (h : Uniform G a c) : Cauchy (base G a c) := by
  intro j hj
  obtain ⟨k,_,p⟩ := uniform ac h hj
  obtain ⟨n,e⟩ := cofinal k
  refine ⟨n,?_⟩
  rintro x y ⟨i,ni,g,f⟩ ⟨j,nj,t,q⟩
  exact p _ _ (tri e (stageLe ni)) (tri e (stageLe nj)) g t _ _ f q

theorem approx (F : Step a c) (hj : 0<j) :
    ∃ n, ∀ x, Late (jumps F) n x → Near j x (total F) := by
  obtain ⟨n,e⟩ := cofinal (budget F j)
  refine ⟨n,?_⟩
  rintro x ⟨i,ni,g,f⟩
  exact StepMesh.uniform f hj (tri e (stageLe ni))

theorem joint (F : Step a c) : Cauchy (jumps F) := by
  intro j hj
  obtain ⟨n,p⟩ := approx F (mulPos (positive 1) hj)
  exact ⟨n,fun x y e f bad => (RelationalTail.split bad (total F)).elim (p y f).1 (p x e).2⟩

open RelationalTail (lower_cutoff)

theorem combine (c1 : Cauchy (base G a c)) (F : Step a c) : Cauchy (mixed G F) := by
  intro j hj
  obtain ⟨i,p⟩ := c1 _ (mulPos (positive 1) hj)
  obtain ⟨k,q⟩ := joint F _ (mulPos (positive 1) hj)
  refine ⟨i+k,?_⟩
  rintro x y ⟨n,in',g,v,w,r,s,rfl⟩ ⟨m,im,t,l,u,a',b',rfl⟩
  exact joinNear (p v l ⟨n,Nat.le_trans (Nat.le_add_right _ _) in',g,r⟩
    ⟨m,Nat.le_trans (Nat.le_add_right _ _) im,t,a'⟩)
    (q w u ⟨n,Nat.le_trans (Nat.le_add_left _ _) in',g,s⟩ ⟨m,Nat.le_trans (Nat.le_add_left _ _) im,t,b'⟩)

#print axioms shared
#print axioms cauchy
#print axioms approx
#print axioms joint
#print axioms combine

theorem jumpValue (s : Supply (jumps F)) (p : Value) :
    (Lower (jumps F) p ↔ lt p (total F)) ∧ (Upper (jumps F) p ↔ lt (total F) p) := by
  have low {x : Value} (e : Lower (jumps F) x) : lt x (total F) := by
    obtain ⟨j,hj,m,t⟩ := e
    obtain ⟨n,q⟩ := approx F hj
    obtain ⟨y,hy⟩ := s (m+n)
    have a := t y (lower_cutoff (Nat.le_add_right _ _) hy)
    have b := (q y (lower_cutoff (Nat.le_add_left _ _) hy)).2
    by_cases l : x.v*(total F).d<(total F).v*x.d
    · exact l
    exact False.elim (b (CutMesh.left hj (order l) a))
  have high {x : Value} (e : Upper (jumps F) x) : lt (total F) x := by
    obtain ⟨j,hj,m,t⟩ := e
    obtain ⟨n,q⟩ := approx F hj
    obtain ⟨y,hy⟩ := s (m+n)
    have a := t y (lower_cutoff (Nat.le_add_right _ _) hy)
    have b := (q y (lower_cutoff (Nat.le_add_left _ _) hy)).1
    by_cases l : (total F).v*x.d<x.v*(total F).d
    · exact l
    exact False.elim (b (CutMesh.right hj (order l) a))
  exact ⟨⟨low,fun h => (RelationalTail.located s (joint F) h).resolve_right (fun e => noLt (refl _) (high e))⟩,
    ⟨high,fun h => (RelationalTail.located s (joint F) h).resolve_left (fun e => noLt (refl _) (low e))⟩⟩

-- The two summands use the very same partition. Only the uniformly continuous
-- rational graph needs dense support; no selection on real tags is made.
theorem integral (ac : le a c) (d : Dense G a c) (h : Uniform G a c) (F : Step a c) :
    Supply (base G a c) ∧ Supply (mixed G F) ∧ Cauchy (mixed G F) ∧
    CutShape.IsCut (base G a c) ∧ CutShape.IsCut (mixed G F) ∧
    ∀ p, (Lower (mixed G F) p ↔ ∃ q r, Lower (base G a c) q ∧ lt r (total F) ∧ lt p (add q r)) ∧
      (Upper (mixed G F) p ↔ ∃ q r, Upper (base G a c) q ∧ lt (total F) r ∧ lt (add q r) p) := by
  have b := cauchy ac h
  have w := combine b F
  obtain ⟨l,r,t,g⟩ := PureSeam.exact_cuts (shared ac d F) b (joint F) w
  refine ⟨l,t,w,CleanCut.cut l b,CleanCut.cut t w,?_⟩
  intro p
  constructor
  · apply ((g p).1).trans
    constructor
    · rintro ⟨q,z,f,j,k⟩
      exact ⟨q,z,f,(jumpValue r z).1.mp j,k⟩
    rintro ⟨q,z,f,j,k⟩
    exact ⟨q,z,f,(jumpValue r z).1.mpr j,k⟩
  apply ((g p).2).trans
  constructor
  · rintro ⟨q,z,f,j,k⟩
    exact ⟨q,z,f,(jumpValue r z).2.mp j,k⟩
  rintro ⟨q,z,f,j,k⟩
  exact ⟨q,z,f,(jumpValue r z).2.mpr j,k⟩

#print axioms jumpValue
#print axioms integral
end MixedMesh
