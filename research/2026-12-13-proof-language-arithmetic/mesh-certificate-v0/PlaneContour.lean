import PlaneBox
set_option autoImplicit false
namespace PlaneTaylor
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector)
open WindowSlope (le area)
open MovingWindow (atom Near)
open PoleFixture (UC Box In)
open RelationalTail (Sep)
open EndpointMotion (add)
open AdjacentSplice (Same)
open PlanarAlgebra (mul EqV)
open SegmentMesh (plus coord)
open SegmentFTC (along diffV)
variable {x y z w a b : Value} {s k m : Int} {p v : Vector}

def Clear (s : Int) (p v : Vector) (a b : Value) :=
  (∀ t, In a b t → Safe s (along p v t)) ∧
  ∃ m : Int, 0<m ∧ ∀ t, In a b t →
    Box m (inv s (along p v t)).1 ∧ Box m (inv s (along p v t)).2

theorem lineGood (a b : Value) (p v : Vector) :
    Pair a b (fun x _ => along p v x) :=
  ⟨sumGood (mulGood (argument _ _) (fixed _ _ _)) (fixed _ _ _),
   sumGood (mulGood (argument _ _) (fixed _ _ _)) (fixed _ _ _)⟩

theorem scalarPull {F : Value → Value} {G : Value → Value → Value} (bnd : Bound a b G)
    (h : ∀ x y, In a b x → In a b y →
      Same (area x y (G x y)) (add (F y) (OrientedCut.neg (F x)))) :
    UC a b (fun x _ => F x) := by
  obtain ⟨m,hm,r⟩ := bnd
  intro k hk
  exact ⟨_,mulPos hk hm,fun x _ z _ ax _ az _ n _ =>
    RateContinuity.pull hk (h x z ax az) (r _ _ ax az) n⟩

theorem reciprocal (d : Clear s p v a b) :
    Pair a b (fun x _ => inv s (along p v x)) := by
  obtain ⟨g,m,hm,t⟩ := d
  let r := fun x => inv s (along p v x)
  have R : BPair a b (fun x y => mul s (mul s (r x) (r y)) v) :=
    mulBPair s (mulBPair s
      (show BPair a b (fun x _ => r x) from ⟨⟨m,hm,fun x _ q _ => (t x q).1⟩,
        ⟨m,hm,fun x _ q _ => (t x q).2⟩⟩)
      (show BPair a b (fun _ y => r y) from ⟨⟨m,hm,fun _ y _ q => (t y q).1⟩,
        ⟨m,hm,fun _ y _ q => (t y q).2⟩⟩))
      ⟨(constant a b v).1.1,(constant a b v).2.1⟩
  have e (x y : Value) (ax : In a b x) (ay : In a b y) :
      EqV (SegmentFTC.weight x y (mul s (mul s (r x) (r y)) v)) (diffV (r y) (r x)) := by
    apply chain (rev (SegmentFTC.cell s p v (mul s (r x) (r y)) x y))
    rw [commute]
    exact invSlope (g x ax) (g y ay)
  exact ⟨⟨⟨m,hm,fun x _ q _ => (t x q).1⟩,scalarPull R.1 (fun x y l r => (e x y l r).1)⟩,
    ⟨⟨m,hm,fun x _ q _ => (t x q).2⟩,scalarPull R.2 (fun x y l r => (e x y l r).2)⟩⟩

theorem uniform (d : Clear s p v a b) :
    Pair a b (fun x y => S s (along p v x) (along p v y)) := by
  have h := lineGood a b p v
  have u := swap h
  have r := reciprocal d
  exact sumPair (mulPair s (constant a b third)
      (sumPair (mulPair s h h) (sumPair (mulPair s h u) (mulPair s u u))))
    (mulPair s (constant a b three) (mulPair s r (swap r)))

theorem diagGood (d : Clear s p v a b) : Pair a b (fun x _ => f s (along p v x)) := by
  have h := lineGood a b p v
  have r := reciprocal d
  exact sumPair (mulPair s h h) (mulPair s (constant a b three) (mulPair s r r))

#print axioms lineGood
#print axioms scalarPull
#print axioms reciprocal
#print axioms uniform
#print axioms diagGood

open MixedMesh (stage)
open CutAudit (lt)
open PolygonMesh (Path Smooth)
open PrimitiveChord (gapV Local)
private theorem trans {r : Value} (h : le x y) (q : le y r) : le x r := by
  have v := scale r.pos h
  have s := scale x.pos q
  rw [switch r.d x.v,timesComm r.d y.d,switch x.v y.d,switch r.d y.v,timesComm r.d x.d,
    switch y.v x.d] at v
  rw [switch x.d r.v,timesComm x.d y.d,switch r.v y.d] at s
  exact unscale y.pos (tri v s)



private theorem clip (hk : 0<k) (e : k≤m) (g : Near m x y) : Near k x y := by
  have t {a b : Value} (r : Sep k a b) : Sep m a b :=
    tri r (rightScale ((gap _ _).mp (RelationalTail.pos hk r)) e)
  exact ⟨fun r => g.1 (t r),fun r => g.2 (t r)⟩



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





def field (s : Int) : SegmentFTC.Field := fun z h => h=f s z
def path (s : Int) (p v : Vector) (ab : lt a b) :
    Path a b (along p v a) (along p v b) := .edge ab (field s) p v

theorem smooth (ab : lt a b) (d : Clear s p v a b) : Smooth (path s p v ab) := by
  refine ⟨fun t _ _ g h e f => ⟨t,_,g,h,e,f,rfl⟩,?_,?_⟩
  · intro k hk
    obtain ⟨m,hm,t⟩ := (diagGood d).1.2 k hk
    refine ⟨m,hm,?_⟩
    rintro x y _ _ ax xb ay yb ⟨u,g,rfl⟩ ⟨v,h,rfl⟩ n
    unfold field at g h
    rw [g,h]
    exact t x x y y ⟨ax,xb⟩ ⟨ax,xb⟩ ⟨ay,yb⟩ ⟨ay,yb⟩ n n
  intro k hk
  obtain ⟨m,hm,t⟩ := (diagGood d).2.2 k hk
  refine ⟨m,hm,?_⟩
  rintro x y _ _ ax xb ay yb ⟨u,g,rfl⟩ ⟨v,h,rfl⟩ n
  unfold field at g h
  rw [g,h]
  exact t x x y y ⟨ax,xb⟩ ⟨ax,xb⟩ ⟨ay,yb⟩ ⟨ay,yb⟩ n n

def prim (s : Int) (i : Bool) (x : Vector) := coord i (H s x)

theorem remainder (d : Clear s p v a b) (i : Bool) :
    Local s i (prim s i) a b (field s) p v := by
  let r := fun x y => mul s (S s (along p v x) (along p v y)) v
  have e := mulPair s (uniform d) (constant a b v)
  have uc : UC a b (fun x y => coord i (r x y)) := by
    cases i
    · exact e.2.2
    exact e.1.2
  intro j hj n
  obtain ⟨k,hk,u⟩ := uc j hj
  obtain ⟨o,ko⟩ := cofinal k
  have m := tri ko (stageLe (Nat.le_add_left o n))
  have hm := positive (n+o)
  refine ⟨n+o,Nat.le_add_right _ _,?_⟩
  intro x y ax xy yb fine
  have xb := trans xy yb
  have ay := trans ax xy
  refine ⟨x,f s (along p v x),ax,xb,rfl,?_,?_⟩
  · intro z xz zy
    exact ⟨fun bad => noLt xz (RelationalTail.pos hm bad),
      fun bad => fine (CutMesh.right hm zy bad)⟩
  have near : Near k y x := clip hk m ⟨fun bad => noLt xy (RelationalTail.pos hm bad),fine⟩
  have h := u x y x x ⟨ax,xb⟩ ⟨ay,yb⟩ ⟨ax,xb⟩ ⟨ax,xb⟩ (self hk x) near
  have first : EqV (SegmentFTC.weight x y (r x y)) (diffV (H s (along p v y)) (H s (along p v x))) := by
    apply chain (rev (SegmentFTC.cell s p v (S s (along p v x) (along p v y)) x y))
    rw [commute]
    exact secant (d.1 x ⟨ax,xb⟩) (d.1 y ⟨ay,yb⟩)
  have second := chain (rev (SegmentFTC.cell s p v (S s (along p v x) (along p v x)) x y))
    (scaleL s _ (diagS s (along p v x)))
  apply PoleFixture.err xy hj h
  · cases i
    · exact first.2
    exact first.1
  cases i
  · exact second.2
  exact second.1

theorem endpoint (ab : lt a b) (d : Clear s p v a b) (i : Bool) :
    RationalAnchor.At (PolygonChord.sums s i (path s p v ab))
      (coord i (diffV (H s (along p v b)) (H s (along p v a)))) := by
  have t := PrimitiveChord.smooth (P:=path s p v ab) (remainder d i) (smooth ab d)
  cases i <;> exact t

#print axioms smooth
#print axioms remainder
#print axioms endpoint
end PlaneTaylor
