import CircleLengths
set_option autoImplicit false
namespace CircleChart
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open MovingWindow (atom Near)
open RelationalTail (Sep Lower Upper Family Supply Late Cauchy Below)
open MixedMesh (stage)
open StepMesh (Grid)
open WindowSlope (le)
open EndpointMotion (add)
open SimplePole (imag loSum hiSum narrow8 bounds)
variable {k : Int} {x y z l u v w : Value}
private theorem sym (x y : Value) : add x y=add y x := by
  unfold add AdjacentSplice.plus
  congr 1
  · exact comm _ _
  · exact timesComm _ _


private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone {z : Value} (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)


private theorem assoc (x y z : Value) : add (add x y) z=add x (add y z) := by
  dsimp only [add,AdjacentSplice.plus]
  congr 1
  · rw [distributeLeft,distributeLeft,slide,slide y.v,asc,switch z.v x.d,
      timesComm x.d z.d,←slide y.v,timesComm x.d (z.v*y.d)]
  · exact slide _ _ _

private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)

private theorem both {z : Value} {r : Value} (h : le x y) (q : le z r) : le (add x z) (add y r) := by
  apply trans (monotone x q)
  rw [sym x r,sym y r]
  exact monotone r h



theorem cross (a : Band x y l u) (b : Band x y v w) : le l w := by
  have n : 0≤w.v := by
    apply unscale v.pos
    rw [Int.mul_zero,timesComm]
    have h := rightScale w.pos b.1
    rw [zeroTimes] at h
    exact tri h b.2.1
  have e := scale (mulPos w.pos w.pos) a.2.2.1
  have f := scale (mulPos l.pos l.pos) b.2.2.2
  have d := mulPos (SimplePole.pos y) (SimplePole.pos x)
  have p : 0<distDen x y := mulPos d d
  have q : sq (l.v*w.d)≤sq (w.v*l.d) := by
    apply unscale p
    unfold sq at e f ⊢
    simp only [slide,switch,timesComm] at e f ⊢
    exact tri e f
  apply order
  intro t
  have h := rightScale l.pos n
  rw [zeroTimes] at h
  have r := ltScale (weakStrict h t) t
  apply noLt q
  by_cases g : 0<w.v*l.d
  · have o := ltScale g t
    rw [timesComm _ (l.v*w.d)] at o
    exact tri o (weak r)
  have s := anti (order g) h
  rw [s,Int.mul_zero] at r
  unfold sq
  rw [s,zeroTimes]
  exact r

theorem intersect {g : Grid k x y} (h : Length g l u) (q : Length g v w) : le l w := by
  induction h generalizing v w with
  | leaf e =>
    cases q with
    | leaf f => exact cross e f
  | join _ _ p r =>
    cases q with
    | join a b => exact both (p a) (r b)

def readings : Family := fun n z =>
  ∃ g : Grid (8*stage n) (atom 0) (atom 1), ∃ l u,
    Length g l u ∧ le l z ∧ le z u ∧ ¬Sep (stage n) l u

theorem supply : Supply readings := by
  intro n
  obtain ⟨g⟩ := StepMesh.supply (show le (atom 0) (atom 1) from weak (positive 0)) (8*stage n)
  have p := lengths (refl _) g
  exact ⟨_,n,Nat.le_refl _,g,_,_,p,refl _,intersect p p,narrow8 (positive n) g⟩

private theorem stageLe {i j : Nat} (h : i≤j) : stage i ≤ stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,PairArithmetic.inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem cofinal (k : Int) : ∃ n, k≤stage n := by
  by_cases h : 0<k
  · obtain ⟨n,e⟩ := oneRep h
    exact ⟨n,e.symm ▸ refl _⟩
  exact ⟨0,tri (order h) (weak (positive 0))⟩







private theorem trim {m : Int} (hk : 0<k) (h : k≤m) (q : ¬Sep m x y) : ¬ Sep k x y :=
  fun e => q (tri e (rightScale ((gap _ _).mp (RelationalTail.pos hk e)) h))

theorem compare (hk : 0<k) : ∃ n, ∀ x y, Late readings n x → Late imag n y → Near k x y := by
  have p := mulPos (positive 1) hk
  have q := mulPos (positive 1) p
  have r := mulPos (positive 1) q
  obtain ⟨i,h⟩ := (PolygonChord.polygon _ SimplePole.ready (-1) false).1.2 _ r
  obtain ⟨j,e⟩ := cofinal (2*(2*k))
  refine ⟨i+j,?_⟩
  rintro x y ⟨m,mn,g,l,u,d,lx,xu,nw⟩ ylate
  have ey := RelationalTail.lower_cutoff (Nat.le_add_right i j) ylate
  have b := tri e (stageLe (Nat.le_trans (Nat.le_add_left j i) mn))
  have f := trim p (tri (show 2*k≤2*(2*k) by
      have w := rightScale p (show (1:Int)≤2 from positive 1)
      rw [Int.one_mul] at w
      exact w) b) nw
  have o := trim q b (narrow8 (positive m) g)
  have cert := lengths (refl _) g
  constructor
  · intro bad
    have a := (RelationalTail.split bad u).resolve_left (fun s => f (CutMesh.left p lx s))
    have t := CutMesh.left p (intersect cert d) a
    have v := (RelationalTail.split t (hiSum g)).resolve_left o
    exact (bounds g).1 ⟨_,r,i,fun z ez => (RelationalTail.split v z).resolve_right (h _ _ ey ez)⟩
  intro bad
  have a := (RelationalTail.split bad l).resolve_right (fun s => f (CutMesh.right p xu s))
  have t := CutMesh.right p (intersect d cert) a
  have v := (RelationalTail.split t (loSum g)).resolve_right o
  exact (bounds g).2 ⟨_,r,i,fun z ez => (RelationalTail.split v z).resolve_left (h _ _ ez ey)⟩

theorem cauchy : Cauchy readings := by
  intro k hk
  obtain ⟨n,e⟩ := compare (mulPos (positive 1) hk)
  obtain ⟨z,q⟩ := (PolygonChord.polygon _ SimplePole.ready (-1) false).1.1 n
  exact ⟨n,fun x y l r h => (RelationalTail.split h z).elim (e y z r q).1 (e x z l q).2⟩

theorem tests (p : Value) :
    (Lower readings p ↔ Lower imag p) ∧ (Upper readings p ↔ Upper imag p) := by
  apply FixedSorted.both supply (PolygonChord.polygon _ SimplePole.ready (-1) false).1.1
  constructor
  · intro k hk
    obtain ⟨n,e⟩ := compare hk
    exact ⟨n,fun x y l r => (e x y l r).2⟩
  intro k hk
  obtain ⟨n,e⟩ := compare hk
  exact ⟨n,fun x y l r => (e y x r l).1⟩

#print axioms cross
#print axioms intersect
#print axioms supply
#print axioms compare
#print axioms cauchy
#print axioms tests
end CircleChart
