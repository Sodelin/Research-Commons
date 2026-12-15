import FineGridIntegralGenerators
set_option autoImplicit false
namespace VanishingGridBudgets
open ModulusZone (Value)
open RationalDensity (Graph)
open ClosureTag (Inside)
open CutHost (Point)
open OrdinaryFreeSeam (Integrates)
open OrdinaryTag (ordinary)
open RelationalTail (Sep Supply Late lower_cutoff)
open NamedGraph (Agree constant)
open WindowSlope (le)
open CutAudit (lt)
open SignedOrderCore PairArithmetic
open EndpointMotion (add)
open MovingWindow (atom Near)
open MetricChart (Close)
open AdjacentSplice (Same)
open PiecewiseMesh (assemble)
open TiledRateBudget (Budget)
open RealWindow (Span readings)
variable {a b x y z l u : Value} {G H : Graph}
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




inductive Grid (G H : Graph) (k : Int) : Value → Value → Value → Prop
  | leaf {x y v} : lt x y → (¬Sep k x y) → le (atom 0) v →
      Budget v (ordinary G x y) (ordinary H x y) → Grid G H k x y v
  | join {x y z u v} : Grid G H k x y u → Grid G H k y z v → Grid G H k x z (add u v)

private theorem add_zero (x : Value) : Same (add x (atom 0)) x := by
  dsimp only [Same,add,AdjacentSplice.plus,atom]
  rw [timesComm x.v 1,Int.one_mul,zeroTimes,Int.add_zero,timesComm x.d 1,Int.one_mul]

private theorem raise {u v : Value} (h : le (atom 0) v) : le u (add u v) :=
  GaugeReplay.carryLe (add_zero u) rfl (monotone u h)

theorem positive {k : Int} (s : Grid G H k x y z) : lt x y := by
  induction s with
  | leaf h _ _ _ => exact h
  | join _ _ h v => exact TubePatch.smaller h (weak v)

theorem nonneg {k : Int} (s : Grid G H k x y z) : le (atom 0) z := by
  induction s with
  | leaf _ _ h _ => exact h
  | join _ _ h v => exact GaugeReplay.carryLe (add_zero (atom 0)) rfl (both h v)

theorem accumulate {k : Int} (g : Integrates G a b) (h : Integrates H a b)
    (s : Grid G H k x y z) (ax : le a x) (yb : le y b) :
    Budget z (ordinary G x y) (ordinary H x y) := by
  induction s with
  | leaf _ _ _ r => exact r
  | @join x z y _ _ p q l r =>
    have xz := positive p
    have zy := positive q
    have az := Spike.Stack.transV ax (weak xz)
    have zb := Spike.Stack.transV (weak zy) yb
    exact TiledRateBudget.splice g h ax xz zy yb (l ax zb) (r az yb)

theorem hit {x y t l u v : Value} {k : Int} (hk : 0<k)
    (m : Grid G H k x y v) (xt : le x t) (ty : le t y)
    (lo : Sep k l t) (hi : Sep k t u) :
    ∃ z d, lt x z ∧ le z y ∧ lt l z ∧ lt z u ∧ Grid G H k x z d ∧ le d v := by
  induction m with
  | @leaf x y v xy fine p a =>
    have ly := RelationalTail.pos hk (CutMesh.right hk ty lo)
    have yu : lt y u := by
      by_cases p : y.v*u.d < u.v*y.d
      · exact p
      · exact False.elim (fine (CutMesh.right hk (order p) (CutMesh.left hk xt hi)))
    exact ⟨y,v,xy,refl _,ly,yu,.leaf xy fine p a,refl _⟩
  | @join x m y v w p q il ir =>
    by_cases z : t.v*m.d<m.v*t.d
    · obtain ⟨u,d,w,xu,l,r,A,bd⟩ := il xt (weak z)
      exact ⟨u,d,w,Spike.Stack.transV xu (weak (positive q)),l,r,A,trans bd (raise (nonneg q))⟩
    · obtain ⟨u,d,w,xu,l,r,A,bd⟩ := ir (order z) ty
      exact ⟨u,add v d,TubePatch.larger (weak (positive p)) w,xu,l,r,.join p A,monotone v bd⟩
private theorem width {x y : Value} (h : lt x y) : Sep (x.d*y.d) x y := by
  have p := scale (mulPos x.pos y.pos) (show 1≤y.v*x.d-x.v*y.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at p
  exact p

private theorem promote {x y : Value} {i k : Int} (hi : 0<i) (e : i≤k) (h : Sep i x y) :
    Sep k x y :=
  tri h (rightScale ((gap _ _).mp (RelationalTail.pos hi h)) e)


def Cofinal (G H : Graph) (a b : Value) :=
  ∀ k j : Int, 0<k → 0<j → ∃ v, Grid G H k a b v ∧ ¬Sep j (atom 0) v

def Site (G H : Graph) (a : Value) (j : Int) (x : Value) :=
  ∃ k v, Grid G H k a x v ∧ ¬Sep j (atom 0) v

theorem vertices_dense (s : Cofinal G H a b) {j : Int} (hj : 0<j) :
    DensePrefixes.DenseSites (Site G H a j) a b := by
  intro t l u at' tb lt' tu
  have h1 := mulPos l.pos t.pos
  have h2 := mulPos t.pos u.pos
  let k := l.d*t.d+t.d*u.d
  have m := FiniteModulusSum.int_sum (l.d*t.d) (t.d*u.d) h1 h2
  have hk : 0<k := tri h1 m.1
  obtain ⟨v,gr,s⟩ := s k j hk hj
  obtain ⟨z,d,az,zb,lz,zu,c,h⟩ := hit hk gr at' tb
    (promote h1 m.1 (width lt')) (promote h2 m.2 (width tu))
  exact ⟨z,weak az,zb,lz,zu,k,d,c,fun bad=>s (CutMesh.right hj h bad)⟩

private theorem move_sep {j : Int} {x e : Value} (s : Sep j x (add x e)) : Sep j (atom 0) e := by
  rw [sym x e] at s
  have r := GaugeReplay.carrySep (show Same x (add (atom 0) x) by
    rw [sym (atom 0) x];exact (add_zero x).symm) rfl s
  exact (FamilyFTC.shiftSep _ _ _ _).mp r

theorem budget_close {L R : RelationalTail.Family} {v : Value} {j : Int} (p : Budget v L R)
    (hj : 0<j) (s : ¬Sep (2*j) (atom 0) v) : Close j L R := by
  have j2 := mulPos (SignedOrderCore.positive 1) hj
  obtain ⟨i,f⟩ := p.1 _ j2
  obtain ⟨k,g⟩ := p.2 _ j2
  refine ⟨i+k,?_⟩
  intro x y hx hy
  have xi := lower_cutoff (Nat.le_add_right i k) hx
  have yi := lower_cutoff (Nat.le_add_right i k) hy
  have xk := lower_cutoff (Nat.le_add_left k i) hx
  have yk := lower_cutoff (Nat.le_add_left k i) hy
  constructor
  · intro b
    exact g y _ yk (assemble xk ⟨k,Nat.le_refl _,rfl⟩)
      ((RelationalTail.split b (add x v)).resolve_left (fun bad=>s (move_sep bad)))
  · intro b
    exact f x _ xi (assemble yi ⟨i,Nat.le_refl _,rfl⟩)
      ((RelationalTail.split b (add y v)).resolve_left (fun bad=>s (move_sep bad)))

theorem represented (g : Integrates G a b) (h : Integrates H a b) (s : Cofinal G H a b)
    {X Y : Point} (xy : Span a b X Y) : Agree (readings G a b X Y) (readings H a b X Y) := by
  have c (j : Int) (hj : 0<j) : Close j (readings G a b X Y) (readings H a b X Y) := by
    let q := 2*TolerantAnchorRecovery.four (TolerantAnchorRecovery.four (TolerantAnchorRecovery.four j))
    have pos2 (i : Int) (h : 0<i) : 0<2*i := mulPos (SignedOrderCore.positive 1) h
    have hq : 0<q := pos2 _ (pos2 _ (pos2 _ (pos2 _ (pos2 _ (pos2 _ (pos2 _ hj))))))
    have h2q := pos2 _ hq
    apply TolerantAnchorRecovery.from_prefixes g h (vertices_dense s h2q) xy j hj
    intro y ay yb t
    obtain ⟨k,v,p,q'⟩ := t
    exact budget_close (accumulate g h p (refl _) (weak yb)) hq q'
  exact ⟨fun j hj=>let ⟨n,f⟩ := c j hj; ⟨n,fun x y p q=>(f x y p q).2⟩,
    fun j hj=>let ⟨n,f⟩ := c j hj; ⟨n,fun x y p q=>(f y x q p).1⟩⟩

theorem rational (g : Integrates G a b) (h : Integrates H a b) (s : Cofinal G H a b) :
    IntrinsicWindowTransport.RationalAgreement G H a b :=
  (RationalDeterminesRepresented1100.equivalent g h).mpr
    (fun _ _ t=>represented g h s t)

#print axioms accumulate
#print axioms hit
#print axioms vertices_dense
#print axioms budget_close
#print axioms represented
#print axioms rational
end VanishingGridBudgets
