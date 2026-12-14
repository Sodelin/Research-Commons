import PoleFixture
set_option autoImplicit false
namespace PoleFixture
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open AdjacentSplice (Same same_trans delta)
open EndpointMotion (add)
open WindowSlope (area le)
open RealLinear (mul slope)
open GaugeReplay (carryAdd carryLe)
open OrientedCut (neg)
open RelationalTail (Sep)
open MovingWindow (Near atom)
variable {x y a b z w l u : Value} {k j m C M : Int}


open PlanarFTC (Vector)
open SegmentFTC (Field along proj)
open PrimitiveChord (Error Local gapV)
open GaugeLedger (unit)
open MixedMesh (stage)
open GaugeReplay (carryArea carrySep)
open PolygonMesh (Path Smooth)
open PlanarAlgebra (zero one)
open SegmentMesh (coord)
variable {s : Int}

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




private theorem ext {p q : Value} (h : p.v=q.v) (d : p.d=q.d) : p=q := by
  cases p;cases q;dsimp only at h d;cases h;cases d;rfl

private theorem nt (k : Int) : k*1=k := (timesComm _ _).trans (Int.one_mul _)
theorem horizontal (x : Value) : (along zero one x).1=x := by
  refine ext ?_ ?_ <;> dsimp only [along,one,zero,PlanarAlgebra.pack,add,AdjacentSplice.plus,mul] <;>
    rw [nt,nt]
  rw [zeroTimes,Int.add_zero]

def vector (x : Value) : Vector := (f x,atom 0)
def field : Field := fun z h => h=vector z.1
def line (ab : CutAudit.lt a b) : Path a b (along zero one a) (along zero one b) :=
  .edge ab field zero one

theorem point (x : Value) : field (along zero one x) (vector x) := by
  unfold field
  rw [horizontal]

private theorem self (hk : 0<k) (x : Value) : Near k x x := by
  have t : ¬Sep k x x := fun bad => noLt (refl _) (RelationalTail.pos hk bad)
  exact ⟨t,t⟩

theorem smooth (ab : CutAudit.lt a b) (d : Clear a b C M) : Smooth (line ab) := by
  refine ⟨fun t _ _ g h e f => ⟨t,_,g,h,e,f,point t⟩,?_,?_⟩
  · intro k hk
    obtain ⟨m,p,t⟩ := uniform d k hk
    refine ⟨m,p,?_⟩
    rintro x y _ _ ax xb ay yb ⟨u,g,rfl⟩ ⟨v,h,rfl⟩ n
    unfold field at g h
    rw [horizontal] at g h
    rw [g,h]
    have z := t x x y y ⟨ax,xb⟩ ⟨ax,xb⟩ ⟨ay,yb⟩ ⟨ay,yb⟩ n n
    exact ⟨fun bad => z.1 (carrySep (diagS x).symm (diagS y).symm bad),
      fun bad => z.2 (carrySep (diagS y).symm (diagS x).symm bad)⟩
  intro k hk
  refine ⟨k,hk,?_⟩
  rintro x y _ _ _ _ _ _ ⟨u,g,rfl⟩ ⟨v,h,rfl⟩ _
  unfold field at g h
  rw [g,h]
  exact self hk (atom 0)

theorem err {t r : Value} (xy : le x y) (hj : 0<j) (h : Near j l u)
    (p : Same (area x y l) t) (q : Same (area x y u) r) : Error hj x y t r := by
  exact ⟨carryLe p (same_trans (GaugeLedger.linear _ _ _ _) (carryAdd q rfl))
      (scaleLe xy (error hj h.2)),
    carryLe q (same_trans (GaugeLedger.linear _ _ _ _) (carryAdd p rfl))
      (scaleLe xy (error hj h.1))⟩

def coefficient (i : Bool) (x : Value) := if i then f x else atom 0
def primitive (i : Bool) (z : Vector) := if i then H z.1 else atom 0

theorem unitProduct (s : Int) (x : Value) (i : Bool) :
    Same (coord i (PlanarAlgebra.mul s (vector x) one)) (coefficient i x) := by
  cases i
  · change Same (PlanarAlgebra.mul s (vector x) one).2 (atom 0)
    dsimp only [Same,vector,PlanarAlgebra.mul,PlanarAlgebra.pack,
      PlanarAlgebra.A,PlanarAlgebra.B,PlanarAlgebra.D,PlanarAlgebra.I,atom,one]
    rw [zeroTimes,zeroTimes,zeroTimes,Int.mul_zero,Int.add_zero,zeroTimes,zeroTimes]
  change Same (PlanarAlgebra.mul s (vector x) one).1 (f x)
  dsimp only [Same,vector,PlanarAlgebra.mul,PlanarAlgebra.pack,
    PlanarAlgebra.A,PlanarAlgebra.B,PlanarAlgebra.D,PlanarAlgebra.R,PlanarAlgebra.I,
    atom,one]
  rw [nt,nt,nt,zeroTimes,Int.mul_zero,zeroTimes,Int.add_zero,nt,nt]

theorem actual (s : Int) (x y : Value) (i : Bool) :
    Same (area x y (coefficient i x))
      (coord i (PlanarAlgebra.mul s (vector x) (SegmentFTC.diffV (along zero one y) (along zero one x)))) := by
  apply same_trans (carryArea (x:=x) (y:=y) rfl rfl (unitProduct s x i).symm)
  cases i
  · exact (SegmentFTC.cell s zero one (vector x) x y).2.symm
  exact (SegmentFTC.cell s zero one (vector x) x y).1.symm

#print axioms horizontal
#print axioms smooth
#print axioms err
#print axioms unitProduct
#print axioms actual

theorem remainder (d : Clear a b C M) (s : Int) (i : Bool) :
    Local s i (primitive i) a b field zero one := by
  intro j hj n
  obtain ⟨k,hk,u⟩ := uniform d _ hj
  obtain ⟨o,ko⟩ := cofinal k
  have m := tri ko (stageLe (Nat.le_add_left o n))
  have hm := positive (n+o)
  refine ⟨n+o,Nat.le_add_right _ _,?_⟩
  intro x y ax xy yb fine
  have xb := trans xy yb
  have ay := trans ax xy
  refine ⟨x,vector x,ax,xb,point x,?_,?_⟩
  · intro z xz zy
    exact ⟨fun bad => noLt xz (RelationalTail.pos hm bad),
      fun bad => fine (CutMesh.right hm zy bad)⟩
  cases i
  · refine err xy hj (self hj (atom 0)) ?_ (actual s x y false)
    change Same (area x y (atom 0)) (add (atom 0) (OrientedCut.neg (atom 0)))
    dsimp only [Same,area,atom,add,AdjacentSplice.plus,OrientedCut.neg]
    rw [Int.mul_zero,Int.neg_zero,zeroTimes,zeroTimes,Int.add_zero,zeroTimes]
  have near : Near k y x := clip hk m ⟨fun bad => noLt xy (RelationalTail.pos hm bad),fine⟩
  have h := u x y x x ⟨ax,xb⟩ ⟨ay,yb⟩ ⟨ax,xb⟩ ⟨ax,xb⟩ (self hk x) near
  have q : Near j (S x y) (f x) := ⟨fun bad => h.1 (carrySep rfl (diagS x).symm bad),
    fun bad => h.2 (carrySep (diagS x).symm rfl bad)⟩
  refine err xy hj q ?_ (actual s x y true)
  change Same (area x y (S x y)) (add (H (along zero one y).1) (OrientedCut.neg (H (along zero one x).1)))
  rw [horizontal,horizontal]
  exact secant (d.2.2 _ ⟨ax,xb⟩).1 (d.2.2 _ ⟨ay,yb⟩).1

theorem endpoint (ab : CutAudit.lt a b) (p : Safe a) (s : Int) (i : Bool) :
    RationalAnchor.At (PolygonChord.sums s i (line ab))
      (gapV (primitive i) (along zero one a) (along zero one b)) :=
  PrimitiveChord.smooth (P:=line ab) (remainder (clearance (weak ab) p) s i)
    (smooth ab (clearance (weak ab) p))

theorem real (ab : CutAudit.lt a b) (p : Safe a) (s : Int) :
    RationalAnchor.At (PolygonChord.sums s true (line ab)) (add (H b) (OrientedCut.neg (H a))) := by
  have e := endpoint ab p s true
  change RationalAnchor.At _ (add (H (along zero one b).1) (OrientedCut.neg (H (along zero one a).1))) at e
  rw [horizontal,horizontal] at e
  exact e

theorem imaginary (ab : CutAudit.lt a b) (p : Safe a) (s : Int) :
    RationalAnchor.At (PolygonChord.sums s false (line ab)) (atom 0) :=
  endpoint ab p s false

#print axioms remainder
#print axioms endpoint
#print axioms real
#print axioms imaginary
end PoleFixture
