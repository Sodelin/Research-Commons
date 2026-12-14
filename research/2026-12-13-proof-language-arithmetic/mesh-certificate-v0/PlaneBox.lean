import PlaneDivided
set_option autoImplicit false
namespace PlaneTaylor
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open WindowSlope (le area)
open MovingWindow (atom Near)
open PoleFixture (UC Box In ucAdd prodNear)
open RelationalTail (Sep)
open EndpointMotion (add)
open AdjacentSplice (Same)
open PlanarAlgebra (mul EqV)
open SegmentMesh (plus)
variable {x y z w a b : Value} {m n k j : Int}
private theorem atomBound (z : Value) :
    ∃ M, (0:Int)<M ∧ le (atom (-M)) z ∧ le z (atom M) := by
  have h : ∃ M, (0:Int)<M ∧ -M≤z.v ∧ z.v≤M := by
    by_cases n : 0<z.v
    · have e := negOrder (weak n)
      rw [Int.neg_zero] at e
      exact ⟨_,n,tri e (weak n),refl _⟩
    by_cases d : 0< -z.v
    · exact ⟨_,d,by rw [Int.neg_neg];exact refl _,tri (order n) (weak d)⟩
    have u := negOrder (order d)
    rw [Int.neg_zero,Int.neg_neg] at u
    exact ⟨1,positive 0,tri (show (-1:Int)≤0 by decide) u,tri (order n) (weak (positive 0))⟩
  obtain ⟨M,p,s,t⟩ := h
  have e := scale p (show 1≤z.d from z.pos)
  rw [timesComm _ 1,Int.one_mul] at e
  have r := negOrder e
  rw [timesComm M z.d,←timesNeg,timesComm] at r
  refine ⟨M,p,?_⟩
  dsimp only [le,atom]
  rw [timesComm z.v 1,Int.one_mul]
  exact ⟨tri r s,tri t e⟩




private theorem clip (hk : 0<k) (e : k≤m) (g : Near m x y) : Near k x y := by
  have t {a b : Value} (r : Sep k a b) : Sep m a b :=
    tri r (rightScale ((gap _ _).mp (RelationalTail.pos hk r)) e)
  exact ⟨fun r => g.1 (t r),fun r => g.2 (t r)⟩

private theorem joint {j : Int} (hk : 0<k) (hj : 0<j) :
    ∃ m : Int, 0<m ∧ k≤m ∧ j≤m := by
  have u := orderJoin (refl k) (weak hj)
  rw [Int.add_zero] at u
  have v := orderJoin (refl j) (weak hk)
  rw [Int.add_zero,comm j] at v
  exact ⟨_,tri hk u,u,v⟩

private theorem eqle (e : Same x y) : le x y := by
  unfold Same at e
  unfold le
  rw [e]
  exact refl _

private theorem rebase (hk : 0<k) (e : Same x y) (f : Same z w) (g : Near k y w) : Near k x z :=
  ⟨fun r => g.1 (CutMesh.left hk (eqle e.symm) (CutMesh.right hk (eqle f) r)),
    fun r => g.2 (CutMesh.left hk (eqle f.symm) (CutMesh.right hk (eqle e) r))⟩



private theorem nt (x y : Int) : (-x)*y= -(x*y) := by rw [timesComm,timesNeg,timesComm]
private theorem boxeq : Box m x ↔ -(m*x.d) ≤ x.v ∧ x.v ≤ m*x.d := by
  dsimp only [Box,le,atom]
  rw [nt,timesComm x.v,Int.one_mul]

theorem boxMul (hm : 0<m) (hn : 0<n) (h : Box m x) (g : Box n y) :
    Box (m*n) (RealLinear.mul x y) := by
  have prod {a b m n : Int} (p : 0<m) (q : 0<n) (u : -m≤a ∧ a≤m) (v : -n≤b ∧ b≤n) : a*b≤m*n := by
    by_cases c : 0<a
    · exact tri (scale c v.2) (rightScale q u.2)
    by_cases d : 0< -a
    · have l := negOrder u.1
      have r := negOrder v.1
      rw [Int.neg_neg] at l r
      have t := tri (scale d r) (rightScale q l)
      rw [nt,timesNeg,Int.neg_neg] at t
      exact t
    have e := negOrder (order d)
    rw [Int.neg_neg,Int.neg_zero] at e
    rw [anti (order c) e,zeroTimes]
    exact weak (mulPos p q)
  have t := mulPos hm x.pos
  have u := mulPos hn y.pos
  have l := boxeq.mp h
  have r := boxeq.mp g
  have ix := negOrder l.1
  rw [Int.neg_neg] at ix
  have low := negOrder (prod t u ⟨negOrder l.2,ix⟩ r)
  rw [nt,Int.neg_neg] at low
  apply boxeq.mpr
  dsimp only [RealLinear.mul]
  rw [slide,switch n x.d,←slide]
  exact ⟨low,prod t u l r⟩

theorem boxAdd (h : Box m x) (g : Box n y) : Box (m+n) (add x y) := by
  have l := boxeq.mp h
  have r := boxeq.mp g
  have lo := orderJoin (rightScale y.pos l.1) (rightScale x.pos r.1)
  have hi := orderJoin (rightScale y.pos l.2) (rightScale x.pos r.2)
  rw [nt,nt,←flipSum,slide,slide n,timesComm y.d x.d,←distributeLeft] at lo
  rw [slide,slide n,timesComm y.d x.d,←distributeLeft] at hi
  exact boxeq.mpr ⟨lo,hi⟩

def Bound (a b : Value) (g : Value → Value → Value) :=
  ∃ m : Int, 0<m ∧ ∀ x y, In a b x → In a b y → Box m (g x y)
def Good (a b : Value) (g : Value → Value → Value) := Bound a b g ∧ UC a b g
def Pair (a b : Value) (g : Value → Value → Vector) :=
  Good a b (fun x y => (g x y).1) ∧ Good a b (fun x y => (g x y).2)
variable {F G : Value → Value → Value} {U V : Value → Value → Vector}

theorem self (hk : 0<k) (x : Value) : Near k x x := by
  have t : ¬Sep k x x := fun bad => noLt (refl _) (RelationalTail.pos hk bad)
  exact ⟨t,t⟩

theorem fixed (a b z : Value) : Good a b (fun _ _ => z) := by
  obtain ⟨m,h,t⟩ := atomBound z
  exact ⟨⟨m,h,fun _ _ _ _ => t⟩,fun k hk => ⟨k,hk,fun _ _ _ _ _ _ _ _ _ _ => self hk z⟩⟩

theorem sumGood (u : Good a b F) (v : Good a b G) :
    Good a b (fun x y => add (F x y) (G x y)) := by
  obtain ⟨m,h,f⟩ := u.1
  obtain ⟨n,p,g⟩ := v.1
  have q := orderJoin (refl m) (weak p)
  rw [Int.add_zero] at q
  exact ⟨⟨_,tri h q,fun x y s t => boxAdd (f x y s t) (g x y s t)⟩,ucAdd u.2 v.2⟩

theorem mulGood (u : Good a b F) (v : Good a b G) :
    Good a b (fun x y => RealLinear.mul (F x y) (G x y)) := by
  obtain ⟨m,h,f⟩ := u.1
  obtain ⟨n,p,g⟩ := v.1
  refine ⟨⟨_,mulPos h p,fun x y s t => boxMul h p (f x y s t) (g x y s t)⟩,?_⟩
  obtain ⟨j,hj,mj,nj⟩ := joint h p
  intro k hk
  have q := mulPos (mulPos (positive 1) hk) hj
  obtain ⟨_,hi,r⟩ := u.2 _ q
  obtain ⟨_,ht,t⟩ := v.2 _ q
  obtain ⟨l,hl,il,tl⟩ := joint hi ht
  refine ⟨l,hl,?_⟩
  have up {m : Int} {x : Value} (e : m≤j) (d : Box m x) : Box j x :=
    boxeq.mpr ⟨tri (negOrder (rightScale x.pos e)) (boxeq.mp d).1,
      tri (boxeq.mp d).2 (rightScale x.pos e)⟩
  intro x y z w a b c d s l
  exact prodNear hk (up nj (g _ _ a b)) (up mj (f _ _ c d))
    (r _ _ _ _ a b c d (clip hi il s) (clip hi il l))
    (t _ _ _ _ a b c d (clip ht tl s) (clip ht tl l))

theorem move (u : Good a b F) (e : ∀ x y, Same (G x y) (F x y)) : Good a b G := by
  obtain ⟨m,h,f⟩ := u.1
  refine ⟨⟨m,h,?_⟩,?_⟩
  · intro x y p q
    exact ⟨GaugeReplay.carryLe rfl (e x y).symm (f _ _ p q).1,
      GaugeReplay.carryLe (e x y).symm rfl (f _ _ p q).2⟩
  intro k hk
  obtain ⟨n,r,f⟩ := u.2 k hk
  exact ⟨n,r,fun _ _ _ _ a b c d s l => rebase hk (e _ _) (e _ _) (f _ _ _ _ a b c d s l)⟩

theorem constant (a b : Value) (v : Vector) : Pair a b (fun _ _ => v) :=
  ⟨fixed _ _ _,fixed _ _ _⟩
theorem sumPair (p : Pair a b U) (q : Pair a b V) :
    Pair a b (fun x y => plus (U x y) (V x y)) :=
  ⟨sumGood p.1 q.1,sumGood p.2 q.2⟩
theorem mulPair (s : Int) (p : Pair a b U) (q : Pair a b V) :
    Pair a b (fun x y => mul s (U x y) (V x y)) := by
  refine ⟨move (sumGood (mulGood p.1 q.1) (mulGood p.2 (mulGood (fixed _ _ (atom s)) q.2))) ?_,
    move (sumGood (mulGood p.1 q.2) (mulGood p.2 q.1)) ?_⟩
  · exact fun _ _ => (SegmentFTC.coordinates _ _ _).1
  exact fun _ _ => (SegmentFTC.coordinates _ _ _).2

#print axioms boxMul
#print axioms boxAdd
#print axioms mulGood
#print axioms mulPair

theorem sumBound (u : Bound a b F) (v : Bound a b G) :
    Bound a b (fun x y => add (F x y) (G x y)) := by
  obtain ⟨m,h,f⟩ := u
  obtain ⟨n,p,g⟩ := v
  have q := orderJoin (refl m) (weak p)
  rw [Int.add_zero] at q
  exact ⟨_,tri h q,fun x y s t => boxAdd (f x y s t) (g x y s t)⟩

theorem mulBound (u : Bound a b F) (v : Bound a b G) :
    Bound a b (fun x y => RealLinear.mul (F x y) (G x y)) := by
  obtain ⟨m,h,f⟩ := u
  obtain ⟨n,p,g⟩ := v
  exact ⟨_,mulPos h p,fun x y s t => boxMul h p (f x y s t) (g x y s t)⟩

theorem moveBound (u : Bound a b F) (e : ∀ x y, Same (G x y) (F x y)) : Bound a b G := by
  obtain ⟨m,h,f⟩ := u
  refine ⟨m,h,?_⟩
  intro x y p q
  exact ⟨GaugeReplay.carryLe rfl (e x y).symm (f _ _ p q).1,
      GaugeReplay.carryLe (e x y).symm rfl (f _ _ p q).2⟩

def BPair (a b : Value) (g : Value → Value → Vector) :=
  Bound a b (fun x y => (g x y).1) ∧ Bound a b (fun x y => (g x y).2)

theorem mulBPair (s : Int) (p : BPair a b U) (q : BPair a b V) :
    BPair a b (fun x y => mul s (U x y) (V x y)) := by
  refine ⟨moveBound (sumBound (mulBound p.1 q.1) (mulBound p.2 (mulBound (fixed _ _ (atom s)).1 q.2))) ?_,
    moveBound (sumBound (mulBound p.1 q.2) (mulBound p.2 q.1)) ?_⟩
  · exact fun _ _ => (SegmentFTC.coordinates _ _ _).1
  exact fun _ _ => (SegmentFTC.coordinates _ _ _).2

theorem argument (a b : Value) : Good a b (fun x _ => x) := by
  obtain ⟨m,h,u,v⟩ := atomBound a
  obtain ⟨n,p,q,r⟩ := atomBound b
  obtain ⟨k,t,f,g⟩ := joint h p
  have trans {x y r : Value} (h : le x y) (q : le y r) : le x r := by
    have v := scale r.pos h
    have s := scale x.pos q
    apply unscale y.pos
    simp only [slide,switch,timesComm] at v s ⊢
    exact tri v s
  refine ⟨⟨k,t,?_⟩,fun k hk => ⟨k,hk,fun _ _ _ _ _ _ _ _ e _ => e⟩⟩
  intro x y l r'
  exact ⟨trans (show le (atom (-k)) (atom (-m)) from rightScale (positive 0) (negOrder f))
    (trans u l.1),trans (trans l.2 r) (show le (atom n) (atom k) from rightScale (positive 0) g)⟩

theorem swap (p : Pair a b U) : Pair a b (fun x y => U y x) := by
  have h {F : Value → Value → Value} (f : Good a b F) : Good a b (fun x y => F y x) := by
    obtain ⟨m,r,t⟩ := f.1
    refine ⟨⟨m,r,fun x y u v => t y x v u⟩,?_⟩
    intro k hk
    obtain ⟨n,q,u⟩ := f.2 k hk
    exact ⟨n,q,fun x y z w a b c d i j => u y x w z b a d c j i⟩
  exact ⟨h p.1,h p.2⟩
#print axioms mulBPair
#print axioms argument
#print axioms swap
end PlaneTaylor
