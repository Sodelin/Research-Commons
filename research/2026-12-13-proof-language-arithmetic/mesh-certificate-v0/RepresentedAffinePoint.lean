import PolynomialAffineDiagonal
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace RepresentedAffinePoint
open ModulusZone (Value)
open CutHost (Point rat)
open RealGrid (guess)
open AdjacentSplice (Same)
open EndpointMotion (add)
open RealLinear (mul)
open MovingWindow (Near atom)
open SignedOrderCore PairArithmetic
open PolynomialAffineCompiler (affine)
open RelationalTail (Family Supply Cauchy Late Lower Upper Sep)
open NamedGraph (Agree constant)
open CalibrationCharacterization (Ready)
open CutAudit (lt)
variable {r s x y z : Value} {X Y : Point}

def graph (r s : Value) (F : Family) : Family :=
  fun n z=>∃ x,F n x ∧ z=affine r s x

theorem late {F : Family} {n : Nat} {v : Value} :
    Late (graph r s F) n v ↔ ∃ x,Late F n x ∧ v=affine r s x := by
  constructor
  · rintro ⟨i,ni,x,p,rfl⟩
    exact ⟨x,⟨i,ni,p⟩,rfl⟩
  · rintro ⟨x,⟨i,ni,p⟩,rfl⟩
    exact ⟨i,ni,x,p,rfl⟩

private theorem translate {u v : Value} {j : Int} (r : Value) (h : Near j u v) :
    Near j (add r u) (add r v) := by
  rw [Spike.Stack.symV r u,Spike.Stack.symV r v]
  exact ⟨fun e=>h.1 ((FamilyFTC.shiftSep _ _ _ _).mp e),
    fun e=>h.2 ((FamilyFTC.shiftSep _ _ _ _).mp e)⟩

theorem modulus (r s : Value) (j : Int) (hj : 0<j) :
    ∃ m : Nat,∀ x y,Near (Int.ofNat m+1) x y → Near j (affine r s x) (affine r s y) := by
  obtain ⟨m,f⟩ := FiniteScalarModulus.scalar s j hj
  exact ⟨m,fun x y h=>translate r (f x y h)⟩

theorem ready (r s : Value) {F : Family} (f : Ready F) : Ready (graph r s F) := by
  refine ⟨fun n=>let ⟨x,e⟩ := f.1 n; ⟨affine r s x,late.mpr ⟨x,e,rfl⟩⟩,?_⟩
  intro j hj
  obtain ⟨m,q⟩ := modulus r s j hj
  obtain ⟨n,p⟩ := f.2 _ (positive m)
  refine ⟨n,?_⟩
  intro u v hu hv
  obtain ⟨x,hx,rfl⟩ := late.mp hu
  obtain ⟨y,hy,rfl⟩ := late.mp hv
  exact (q x y ⟨p y x hy hx,p x y hx hy⟩).2

theorem congr (r s : Value) {F H : Family} (e : Agree F H) : Agree (graph r s F) (graph r s H) := by
  have b {F H : Family} (h : Agree F H) : RelationalTail.Below (graph r s F) (graph r s H) := by
    intro j hj
    obtain ⟨m,p⟩ := modulus r s j hj
    obtain ⟨n,q⟩ := NamedContinuity.close_of_agree h (positive m)
    refine ⟨n,?_⟩
    intro u v hu hv
    obtain ⟨x,hx,rfl⟩ := late.mp hu
    obtain ⟨y,hy,rfl⟩ := late.mp hv
    exact (p x y (q x y hx hy)).2
  exact ⟨b e,b ⟨e.2,e.1⟩⟩

def point (r s : Value) (X : Point) : Point :=
  let p := ready r s (RealGrid.ready X)
  CutHost.value (CleanCut.cut p.1 p.2)

theorem guess_exact (r s : Value) (X : Point) :
    Agree (guess (point r s X)) (graph r s (guess X)) := by
  have f := RealGrid.ready (point r s X)
  have p := ready r s (RealGrid.ready X)
  apply (RelationalTail.same_iff f.1 p.1 f.2 p.2).mpr
  intro v
  exact (RealGrid.tests (point r s X) v).1

theorem respects (r s : Value) (e : CutHost.Same X Y) :
    CutHost.Same (point r s X) (point r s Y) := by
  have a := RealGrid.ready X
  have b := RealGrid.ready Y
  have eq := (RelationalTail.same_iff a.1 b.1 a.2 b.2).mpr
    (fun p=>(RealGrid.tests X p).1.trans ((e p).1.trans (RealGrid.tests Y p).1.symm))
  exact FixedSorted.both (ready r s a).1 (ready r s b).1 (congr r s eq)

theorem rational (r s x : Value) : CutHost.Same (point r s (rat x)) (rat (affine r s x)) := by
  have p := ready r s (RealGrid.ready (rat x))
  have q := RealGrid.ready (rat (affine r s x))
  have t := (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (JoinAudit.exact_enough p.1 q.1 p.2 q.2 (fun n=>
      ⟨_,_,late.mpr ⟨x,RealGrid.fixed x n,rfl⟩,RealGrid.fixed (affine r s x) n,rfl⟩))
  intro v
  exact ⟨(FixedSorted.both p.1 q.1 t v).1.trans (RealGrid.tests (rat (affine r s x)) v).1,
    (FixedSorted.both p.1 q.1 t v).2.trans (RealGrid.tests (rat (affine r s x)) v).2⟩

private theorem zero_affine (r x : Value) : Same (affine r (atom 0) x) r := by
  dsimp only [Same,affine,add,mul,AdjacentSplice.plus,atom]
  rw [Int.mul_zero,zeroTimes,Int.add_zero,slide r.v,timesComm r.d (x.d*1)]

theorem collapse (r : Value) (X : Point) : CutHost.Same (point r (atom 0) X) (rat r) := by
  have f := RealGrid.ready X
  have p := ready r (atom 0) f
  have q := RealGrid.ready (rat r)
  have t := (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (JoinAudit.exact_enough p.1 q.1 p.2 q.2 (by
      intro n
      obtain ⟨x,hx⟩ := f.1 n
      exact ⟨_,r,late.mpr ⟨x,hx,rfl⟩,RealGrid.fixed r n,zero_affine r x⟩))
  intro v
  exact ⟨(FixedSorted.both p.1 q.1 t v).1.trans (RealGrid.tests (rat r) v).1,
    (FixedSorted.both p.1 q.1 t v).2.trans (RealGrid.tests (rat r) v).2⟩


private theorem sep_positive (h : 0<s.v) {j : Int} (p : Sep j x y) :
    Sep (j*s.d) (affine r s x) (affine r s y) := by
  unfold affine
  rw [Spike.Stack.symV r (mul x s),Spike.Stack.symV r (mul y s)]
  apply (FamilyFTC.shiftSep _ _ _ _).mpr
  have w : 0<j*(y.v*x.d-x.v*y.d) := tri (mulPos x.pos y.pos) p
  have z := rightScale w (show (1:Int)≤s.v from h)
  rw [Int.one_mul] at z
  have q := scale (mulPos s.pos s.pos) (tri p z)
  dsimp only [RelationalTail.Sep,mul]
  simp only [timesSub,subTimes,timesComm,slide,switch] at q ⊢
  exact q

private theorem neg_mul (x s : Value) : mul x (OrientedCut.neg s)=OrientedCut.neg (mul x s) := by
  dsimp only [mul,OrientedCut.neg]
  congr 1
  exact timesNeg _ _

private theorem sep_negative (h : s.v<0) {j : Int} (p : Sep j x y) :
    Sep (j*s.d) (affine r s y) (affine r s x) := by
  have hp : 0<(OrientedCut.neg s).v := by
    change 0< -s.v
    have h' := negOrder (show s.v+1≤0 from h)
    rw [Int.neg_zero,flipSum] at h'
    have q := orderJoin h' (refl (1:Int))
    rw [comm 0 (1:Int),Int.add_zero,asc,comm (-1:Int) 1,PairArithmetic.inverse,Int.add_zero] at q
    exact q
  have t := sep_positive (r:=r) hp p
  unfold affine at t ⊢
  rw [Spike.Stack.symV r (mul x (OrientedCut.neg s)),Spike.Stack.symV r (mul y (OrientedCut.neg s)),
    neg_mul,neg_mul] at t
  have u := OrientedCut.reflected.mp ((FamilyFTC.shiftSep _ _ _ _).mp t)
  rw [Spike.Stack.symV r (mul y s),Spike.Stack.symV r (mul x s)]
  exact (FamilyFTC.shiftSep _ _ _ _).mpr u

theorem lower_pos (h : 0<s.v) (p : X.L x) : (point r s X).L (affine r s x) := by
  obtain ⟨j,hj,n,l⟩ := RealGrid.lower p
  refine ⟨j*s.d,mulPos hj s.pos,n,?_⟩
  intro v hv
  obtain ⟨y,hy,rfl⟩ := late.mp hv
  exact sep_positive h (l y hy)

theorem upper_pos (h : 0<s.v) (p : X.U x) : (point r s X).U (affine r s x) := by
  obtain ⟨j,hj,n,l⟩ := RealGrid.upper p
  refine ⟨j*s.d,mulPos hj s.pos,n,?_⟩
  intro v hv
  obtain ⟨y,hy,rfl⟩ := late.mp hv
  exact sep_positive h (l y hy)

theorem lower_neg (h : s.v<0) (p : X.U x) : (point r s X).L (affine r s x) := by
  obtain ⟨j,hj,n,l⟩ := RealGrid.upper p
  refine ⟨j*s.d,mulPos hj s.pos,n,?_⟩
  intro v hv
  obtain ⟨y,hy,rfl⟩ := late.mp hv
  exact sep_negative h (l y hy)

theorem upper_neg (h : s.v<0) (p : X.L x) : (point r s X).U (affine r s x) := by
  obtain ⟨j,hj,n,l⟩ := RealGrid.lower p
  refine ⟨j*s.d,mulPos hj s.pos,n,?_⟩
  intro v hv
  obtain ⟨y,hy,rfl⟩ := late.mp hv
  exact sep_negative h (l y hy)

theorem preserves (h : 0<s.v) (e : CutHost.less X Y) : CutHost.less (point r s X) (point r s Y) :=
  let ⟨x,u,l⟩ := e;⟨affine r s x,upper_pos h u,lower_pos h l⟩

theorem reverses (h : s.v<0) (e : CutHost.less X Y) : CutHost.less (point r s Y) (point r s X) :=
  let ⟨x,u,l⟩ := e;⟨affine r s x,upper_neg h l,lower_neg h u⟩


open WindowSlope (le)
open ClosureTag (Inside)
open RealWindow (Span)
variable {a b c d : Value}
private theorem mix (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide,switch b c,←slide a c]

private theorem monotone (x : Value) (h : le y z) : le (add x y) (add x z) := by
  dsimp only [le,add,AdjacentSplice.plus]
  rw [distributeLeft,distributeLeft,mix x.v y.d,mix x.v z.d,timesComm z.d y.d,
    timesComm x.d z.d,timesComm x.d y.d,mix y.v x.d z.d,mix z.v x.d y.d]
  exact orderJoin (refl _) (rightScale (mulPos x.pos x.pos) h)



private theorem monotone_mul (h : 0<s.v) (p : le x y) : le (mul x s) (mul y s) := by
  have q := scale (mulPos h s.pos) p
  dsimp only [le,mul]
  simp only [timesComm,slide,switch] at q ⊢
  exact q

private theorem anti_mul (h : s.v<0) (p : le x y) : le (mul y s) (mul x s) := by
  have w : 0< -s.v := by
    have v := negOrder (show s.v+1≤0 from h)
    rw [Int.neg_zero,flipSum] at v
    have z := orderJoin v (refl (1:Int))
    rw [comm 0 (1:Int),Int.add_zero,asc,comm (-1:Int) 1,PairArithmetic.inverse,Int.add_zero] at z
    exact z
  have z := scale (mulPos w s.pos) p
  have f := negOrder z
  dsimp only [le,mul]
  rw [timesComm (-s.v),timesNeg] at f
  simp only [timesNeg,Int.neg_neg,timesComm,slide,switch] at f ⊢
  exact f

theorem bounds_pos (h : 0<s.v) (p : le a x) (q : le x b) :
    le (affine r s a) (affine r s x) ∧ le (affine r s x) (affine r s b) :=
  ⟨monotone r (monotone_mul h p),monotone r (monotone_mul h q)⟩

theorem bounds_neg (h : s.v<0) (p : le a x) (q : le x b) :
    le (affine r s b) (affine r s x) ∧ le (affine r s x) (affine r s a) :=
  ⟨monotone r (anti_mul h q),monotone r (anti_mul h p)⟩

private theorem width {u v : Value} (h : lt u v) : Sep (u.d*v.d) u v := by
  have p := scale (mulPos u.pos v.pos) (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at p
  exact p

theorem inside_image (sx : Supply (NamedWindowTransfer.restrict a b X))
    (p : ∀ x,le a x → le x b → le c (affine r s x) ∧ le (affine r s x) d) :
    Inside c d (point r s X) := by
  have sg : Supply (graph r s (NamedWindowTransfer.restrict a b X)) :=
    fun n=>let ⟨x,q⟩ := sx n; ⟨_,late.mpr ⟨x,q,rfl⟩⟩
  have ea := congr r s (NamedWindowTransfer.restricted_agree (a:=a) (b:=b) (X:=X))
  have tr := FixedSorted.both (ready r s (RealGrid.ready X)).1 sg ea
  constructor
  · intro u h
    apply (tr u).1.mpr
    refine ⟨_,mulPos u.pos c.pos,0,?_⟩
    intro v hv
    obtain ⟨x,⟨_,_,_,ax,xb⟩,rfl⟩ := late.mp hv
    exact CutMesh.right (mulPos u.pos c.pos) (p x ax xb).1 (width h)
  · intro u h
    apply (tr u).2.mpr
    refine ⟨_,mulPos d.pos u.pos,0,?_⟩
    intro v hv
    obtain ⟨x,⟨_,_,_,ax,xb⟩,rfl⟩ := late.mp hv
    exact CutMesh.left (mulPos d.pos u.pos) (p x ax xb).2 (width h)

theorem span_pos {G : RationalDensity.Graph} (d : RationalDensity.Dense G a b)
    (sxy : Span a b X Y) (hs : 0<s.v) :
    Span (affine r s a) (affine r s b) (point r s X) (point r s Y) := by
  obtain ⟨x,y⟩ := NamedWindowTransfer.restricted_supply d sxy
  exact ⟨(inside_image x (fun _=>bounds_pos hs)).1,preserves hs sxy.2.1,
    (inside_image y (fun _=>bounds_pos hs)).2⟩

theorem span_neg {G : RationalDensity.Graph} (d : RationalDensity.Dense G a b)
    (sxy : Span a b X Y) (hs : s.v<0) :
    Span (affine r s b) (affine r s a) (point r s Y) (point r s X) := by
  obtain ⟨x,y⟩ := NamedWindowTransfer.restricted_supply d sxy
  exact ⟨(inside_image y (fun _=>bounds_neg hs)).1,reverses hs sxy.2.1,
    (inside_image x (fun _=>bounds_neg hs)).2⟩


theorem restricted_transport :
    Agree (graph r s (NamedWindowTransfer.restrict a b X))
      (NamedWindowTransfer.restrict c d (point r s X)) := by
  have Xr := RealGrid.ready X
  have R := (ready r s Xr).1
  have S := (RealGrid.ready (point r s X)).1
  have e := congr r s (NamedWindowTransfer.restricted_agree (a:=a) (b:=b) (X:=X))
  have f := guess_exact r s X
  exact NamedGraph.trans S (NamedGraph.trans R ⟨e.2,e.1⟩ ⟨f.2,f.1⟩)
    NamedWindowTransfer.restricted_agree

theorem sign_fixture :
    CutHost.less (point (atom 0) (atom 2) (rat (atom 0))) (point (atom 0) (atom 2) (rat (atom 1))) ∧
    CutHost.less (point (atom 0) (atom (-2)) (rat (atom 1))) (point (atom 0) (atom (-2)) (rat (atom 0))) :=
  let e : CutHost.less (rat (atom 0)) (rat (atom 1)) := CutHost.embed.mpr (show (0:Int)<1 from positive 0)
  ⟨preserves (positive 1) e,reverses (show (-2:Int)<0 from (by decide)) e⟩

#print axioms restricted_transport
#print axioms sign_fixture
#print axioms inside_image
#print axioms span_pos
#print axioms span_neg
#print axioms preserves
#print axioms reverses
#print axioms late
#print axioms ready
#print axioms congr
#print axioms point
#print axioms guess_exact
#print axioms respects
#print axioms rational
#print axioms collapse
end RepresentedAffinePoint
