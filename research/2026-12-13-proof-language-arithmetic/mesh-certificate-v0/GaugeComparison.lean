import GaugeReadings
set_option autoImplicit false
namespace GaugeComparison
open ModulusZone (Value)
open RelationalTail (Family Late Supply Below Sep lower_cutoff Cauchy Lower Upper)
open SignedOrderCore PairArithmetic
open WindowSlope (le area)
open AdjacentSplice (delta)
open EndpointMotion (add)
open NamedGraph (Agree)
open CompletedGauge (Derivative Division chart cousin)
open GaugeLedger (Ledger readings bracket small convergence)
open GaugeWindow (increment)
open CutAudit (lt Core)
variable {a b x y z l u : Value} {j k : Int} {F G : Family}
variable {P Q : Value → Family} {D E : (Value → Prop) → (Value → Prop) → Family → Prop}

-- The comparison uses only the ordinate order at a single completed
-- tag. Different primitive representations, different ordinate names,
-- and different local charts are allowed.
def Ordered (D E : (Value → Prop) → (Value → Prop) → Family → Prop) (a b : Value) :=
  ∀ L U, Core L U → (∀ x, lt x a → L x) → (∀ y, lt b y → U y) →
    ∀ Y Z, D L U Y → E L U Z → Supply Y → Supply Z → Cauchy Y → Cauchy Z → Below Y Z

-- Elementary rational order calculations adapted from GaugeLedger
-- and CompletedGauge.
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


def Pair (P Q : Value → Family)
    (D E : (Value → Prop) → (Value → Prop) → Family → Prop)
    (a b : Value) (j k : Int) (x y : Value) :=
  ∃ l u v w, Ledger P D a b j k x y l u ∧ Ledger Q E a b j k x y v w ∧ le l w

theorem together (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : Derivative P D a b) (g : Derivative Q E a b)
    (s : EndpointTest.Supplied P a b) (t : EndpointTest.Supplied Q a b)
    (o : Ordered D E a b) (hj : 0<j) (hk : 0<k) :
    Pair P Q D E a b j k a b := by
  have local' : Division (Pair P Q D E a b j k) a b := by
    apply cousin ab hk bar
    intro L U c lo hi
    obtain ⟨p,q,l,u,f⟩ := chart h s hj L U c lo hi
    obtain ⟨r,z,v,w,i⟩ := chart g t hj L U c lo hi
    obtain ⟨Y,dy,sy,cy,ly,_⟩ := f.2.2.2.1
    obtain ⟨Z,ez,sz,cz,_,wz⟩ := i.2.2.2.1
    have yz := o L U c lo hi Y Z dy ez sy sz cy cz
    have lw := weak (CleanCut.separated sz (RelationalTail.lower_transfer sy yz ly) wz)
    obtain ⟨m,ml,pm,rm⟩ : ∃ m, L m ∧ le p m ∧ le r m := by
      by_cases e : p.v*r.d<r.v*p.d
      · exact ⟨r,i.1,weak e,refl _⟩
      exact ⟨p,f.1,refl _,order e⟩
    obtain ⟨n,nu,nq,nz⟩ : ∃ n, U n ∧ le n q ∧ le n z := by
      by_cases e : q.v*z.d<z.v*q.d
      · exact ⟨q,f.2.1,refl _,weak e⟩
      exact ⟨z,i.2.1,order e,refl _⟩
    refine ⟨m,n,ml,nu,?_⟩
    intro x y ax xy yb mx yn nx ny narrow
    exact ⟨_,_,_,_,.leaf ax xy yb narrow c lo hi f (tl pm mx) (tt yn nq) nx ny,
      .leaf ax xy yb narrow c lo hi i (tl rm mx) (tt yn nz) nx ny,scaleLe xy lw⟩
  have collapse {x y : Value} (d : Division (Pair P Q D E a b j k) x y) :
      Pair P Q D E a b j k x y := by
    induction d with
    | leaf w => exact w
    | split _ _ left right =>
      obtain ⟨_,_,_,_,e,f,u⟩ := left
      obtain ⟨_,_,_,_,r,z,v⟩ := right
      exact ⟨_,_,_,_,.join e r,.join f z,both u v⟩
  exact collapse local'

#print axioms together

theorem ordered_rows (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : Derivative P D a b) (g : Derivative Q E a b)
    (s : EndpointTest.Supplied P a b) (t : EndpointTest.Supplied Q a b)
    (o : Ordered D E a b) (n : Nat) :
    ∃ l w, readings P D a b n l ∧ readings Q E a b n w ∧ le l w := by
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
  obtain ⟨l,u,v,w,d,e,lw⟩ := together ab bar h g s t o j (positive n)
  obtain ⟨_,_,_,su⟩ := bracket d s j
  obtain ⟨_,_,_,sw⟩ := bracket e t j
  exact ⟨l,w,⟨_,_,l,u,j,positive n,d,small (positive n) j p su,refl _,(bracket d s j).2.2.1⟩,
    ⟨_,_,v,w,j,positive n,e,small (positive n) j p sw,(bracket e t j).2.2.1,refl _⟩,lw⟩

#print axioms ordered_rows

-- Cofinal order witnesses suffice, even if other pairs of readings
-- cross. Equality of rational readings is nowhere required.
theorem cofinal (c : Cauchy F) (d : Cauchy G)
    (w : ∀ n, ∃ l u, F n l ∧ G n u ∧ le l u) : Below F G := by
  intro k hk
  have p := mulPos (positive 1) hk
  obtain ⟨i,f⟩ := c _ p
  obtain ⟨m,g⟩ := d _ p
  obtain ⟨l,u,fl,gu,lu⟩ := w (i+m)
  refine ⟨i+m,?_⟩
  intro x y hx hy bad
  have ly := (RelationalTail.split bad l).resolve_right
    (f x l (lower_cutoff (Nat.le_add_right _ _) hx) ⟨_,Nat.le_add_right _ _,fl⟩)
  exact g u y ⟨_,Nat.le_add_left _ _,gu⟩ (lower_cutoff (Nat.le_add_left _ _) hy)
    (CutMesh.right p lu ly)

theorem compare (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : Derivative P D a b) (g : Derivative Q E a b)
    (s : EndpointTest.Supplied P a b) (t : EndpointTest.Supplied Q a b)
    (o : Ordered D E a b) : Below (increment P a b) (increment Q a b) := by
  obtain ⟨sp,cp,ep,_⟩ := convergence ab bar h s
  obtain ⟨sq,cq,eq,_⟩ := convergence ab bar g t
  have v := cofinal cp cq (ordered_rows ab bar h g s t o)
  exact WeakAnchored.through sp ep.2 (WeakAnchored.through sq v eq.1)

-- Under a common single-valued derivative assignment, increments
-- agree, although neither primitive needs a specified base value.
theorem unique (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : Derivative P D a b) (g : Derivative Q D a b)
    (s : EndpointTest.Supplied P a b) (t : EndpointTest.Supplied Q a b)
    (o : Ordered D D a b) : Agree (increment P a b) (increment Q a b) :=
  ⟨compare ab bar h g s t o,compare ab bar g h t s o⟩

theorem unique_cuts (ab : le a b) (bar : GaugeBar.Bar a b)
    (h : Derivative P D a b) (g : Derivative Q D a b)
    (s : EndpointTest.Supplied P a b) (t : EndpointTest.Supplied Q a b)
    (o : Ordered D D a b) (p : Value) :
    (Lower (increment P a b) p ↔ Lower (increment Q a b) p) ∧
    (Upper (increment P a b) p ↔ Upper (increment Q a b) p) :=
  FixedSorted.both (PrimitiveIncrement.supply (s b ab (refl _)) (s a (refl _) ab))
    (PrimitiveIncrement.supply (t b ab (refl _)) (t a (refl _) ab))
    (unique ab bar h g s t o) p

#print axioms cofinal
#print axioms compare
#print axioms unique
#print axioms unique_cuts
end GaugeComparison
