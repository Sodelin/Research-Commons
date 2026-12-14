import LevelPoint
import NamedContinuity
import OutputAudit
set_option autoImplicit false
namespace RealLinear
open ModulusZone (Value)
open RelationalTail (Family Supply Cauchy Below Lower Upper Late lower_cutoff Sep)
open SignedOrderCore PairArithmetic
open AnchoredMean (Up)
open WindowSlope (area le)
open CutAudit (lt Core)
open NamedGraph (constant Agree)
open EndpointMotion (add)
open OrientedCut (neg)
open AdjacentSplice (Same delta)
open ReverseLocal (atPoint)
open MovingWindow (atom Near)
open CenterTilt (Bracket)
variable {X Y Z F G : Family} {l u x y z a b f g : Value} {k m : Int}

def mul (x z : Value) : Value := ⟨x.v*z.v,x.d*z.d,mulPos x.pos z.pos⟩
def product (X Z : Family) : Family :=
  fun n p => ∃ x z, Late X n x ∧ Late Z n z ∧ p=mul x z
def P (Z : Family) (x : Value) : Family := product (constant x) Z
def density (Z : Family) (_ : Value) := Z

-- The weak representation condition admits saturated rational nodes.
structure Reads (X Z F : Family) : Prop where
  unpack : ∀ n f, Late F n f → ∃ x z, Late X n x ∧ Late Z n z ∧ Same f (mul x z)
  pack : ∀ n x z, Late X n x → Late Z n z → Late F n (mul x z)

theorem center (X Z : Family) : Reads X Z (product X Z) := by
  constructor
  · rintro n f ⟨i,g,x,z,a,b,rfl⟩
    exact ⟨x,z,lower_cutoff g a,lower_cutoff g b,rfl⟩
  exact fun n x z a b => ⟨n,Nat.le_refl _,x,z,a,b,rfl⟩

theorem edge (x : Value) (Z : Family) : Reads (constant x) Z (atPoint (P Z) x) := by
  constructor
  · rintro n f ⟨i,g,y,e,w,z,⟨_,_,r⟩,b,rfl⟩
    change w=y at r
    subst w
    refine ⟨x,z,⟨n,Nat.le_refl _,rfl⟩,lower_cutoff g b,?_⟩
    have u := congrArg (fun t => t*(z.v*z.d)) (show y.v*x.d=x.v*y.d from e)
    dsimp only [Same,mul]
    simp only [slide,switch,timesComm] at u ⊢
    exact u
  exact fun n y z a b => ⟨n,Nat.le_refl _,x,rfl,y,z,a,b,rfl⟩

theorem supply (h : Reads X Z F) (sx : Supply X) (sz : Supply Z) : Supply F := by
  intro n
  obtain ⟨a,l⟩ := sx n
  obtain ⟨b,r⟩ := sz n
  exact ⟨_,h.pack _ _ _ l r⟩

theorem slope (x y z : Value) :
    Same (area x y z) (add (mul y z) (neg (mul x z))) := by
  dsimp only [Same,area,delta,add,AdjacentSplice.plus,OrientedCut.neg,mul]
  rw [timesComm (-_),timesNeg,←Int.sub_eq_add_neg]
  apply anti <;> simp only [subTimes,timesSub,slide,timesComm,switch] <;> exact refl _

private theorem commutes (x z : Value) : mul x z=mul z x := by
  have ext {p q : Value} (h : p.v=q.v) (d : p.d=q.d) : p=q := by
    cases p;cases q;dsimp only at h d;cases h;cases d;rfl
  exact ext (timesComm x.v z.v) (timesComm x.d z.d)

private theorem bounded (s : Supply X) (c : Cauchy X) :
    ∃ m : Int, 0<m ∧ ∃ n, ∀ x, Late X n x → le (atom (-m)) x ∧ le x (atom m) := by
  obtain ⟨m,t,⟨i,p,u,r⟩,⟨j,q,v,g⟩⟩ := RateContinuity.limits s c
  exact ⟨m,t,u+v,fun x h => ⟨weak (RelationalTail.pos p (r x (lower_cutoff (Nat.le_add_right _ _) h))),
    weak (RelationalTail.pos q (g x (lower_cutoff (Nat.le_add_left _ _) h)))⟩⟩

private theorem eqle (e : Same x y) : le x y := by
  unfold Same at e
  unfold le
  rw [e];exact refl _

theorem compare (a : Reads X Z F) (b : Reads Y Z G) (sy : Supply Y) (cy : Cauchy Y)
    (sz : Supply Z) (cz : Cauchy Z) (xy : Agree X Y) : Below F G := by
  intro j hj
  have ht : 0<2*j := mulPos (positive 1) hj
  obtain ⟨m,p,i,t⟩ := bounded sy cy
  obtain ⟨k,q,r,u⟩ := bounded sz cz
  obtain ⟨v,h⟩ := NamedContinuity.close_of_agree xy (mulPos ht q)
  obtain ⟨w,g⟩ := NamedContinuity.close_of_agree (show Agree Z Z from ⟨cz,cz⟩) (mulPos ht p)
  refine ⟨(i+r)+(v+w),?_⟩
  intro A B s e bad
  obtain ⟨x,z,hx,hz,ez⟩ := a.unpack _ _ s
  obtain ⟨y,d,hy,hd,ed⟩ := b.unpack _ _ e
  have yy := t y (lower_cutoff (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) hy)
  have zz := u z (lower_cutoff (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) hz)
  have vv := Nat.le_trans (Nat.le_add_right v w) (Nat.le_add_left (v+w) (i+r))
  have ww := Nat.le_trans (Nat.le_add_left w v) (Nat.le_add_left (v+w) (i+r))
  have r1 := RateContinuity.pull ht (slope x y z) zz (h _ _ (lower_cutoff vv hx) (lower_cutoff vv hy))
  have r2 := RateContinuity.pull ht (slope z d y) yy (g _ _ (lower_cutoff ww hz) (lower_cutoff ww hd))
  rw [commutes z y,commutes d y] at r2
  have bx := CutMesh.left hj (eqle (show Same (mul y d) B from ed.symm)) (CutMesh.right hj (eqle ez) bad)
  exact (RelationalTail.split bx (mul y z)).elim r2.2 r1.2

theorem hits (a : Reads X Z F) (b : Reads Y Z G) (sx : Supply X) (sy : Supply Y)
    (sz : Supply Z) (lo : Lower Z l) (hi : Upper Z u) (xy : Up X Y) :
    PositiveComparison.Hits X F Y G l u := by
  obtain ⟨k,p,i,t⟩ := lo
  obtain ⟨r,q,j,g⟩ := hi
  obtain ⟨m,h,w,d⟩ := xy
  intro n
  obtain ⟨x,rx⟩ := sx (n+w)
  obtain ⟨y,ry⟩ := sy (n+w)
  obtain ⟨z,rz⟩ := sz (n+(i+j))
  have x' := lower_cutoff (Nat.le_add_right _ _) rx
  have y' := lower_cutoff (Nat.le_add_right _ _) ry
  have z' := lower_cutoff (Nat.le_add_right _ _) rz
  have z'' := lower_cutoff (Nat.le_add_left _ _) rz
  exact ⟨x,_,y,_,z,x',a.pack _ _ _ x' z',y',b.pack _ _ _ y' z',
    RelationalTail.pos h (d x y (lower_cutoff (Nat.le_add_left _ _) rx) (lower_cutoff (Nat.le_add_left _ _) ry)),
    slope x y z,weak (RelationalTail.pos p (t z (lower_cutoff (Nat.le_add_right _ _) z''))),
    weak (RelationalTail.pos q (g z (lower_cutoff (Nat.le_add_left _ _) z'')))⟩

theorem bracket (a : Reads X Z F) (b : Reads Y Z G) (sx : Supply X) (sy : Supply Y)
    (sz : Supply Z) (cx : Cauchy X) (cy : Cauchy Y) (cz : Cauchy Z)
    (lo : Lower Z l) (hi : Upper Z u) (xy : Below X Y) : Bracket False X F Y G l u :=
  PositiveComparison.compare sx sy (supply a sx sz) (supply b sy sz) cx cy
    (compare a a sx cx sz cz ⟨cx,cx⟩) (compare b b sy cy sz cz ⟨cy,cy⟩) xy
    (fun e => ⟨compare a b sy cy sz cz e,compare b a sx cx sz cz ⟨e.2,e.1⟩⟩)
    (hits a b sx sy sz lo hi)
#print axioms compare
#print axioms bracket

private theorem fixed (x : Value) : Supply (constant x) :=
  fun n => ⟨x,n,Nat.le_refl _,rfl⟩

private theorem stable (x : Value) : Cauchy (constant x) := by
  intro k hk
  refine ⟨0,?_⟩
  rintro y z ⟨_,_,a⟩ ⟨_,_,b⟩ h
  change y=x at a
  change z=x at b
  subst y z
  exact noLt (refl _) (RelationalTail.pos hk h)

private theorem drop {n : Nat} (e : Late (atPoint (density Z) x) n z) : Late Z n z := by
  obtain ⟨i,h,_,_,g⟩ := e
  exact ⟨i,h,g⟩

theorem valid (sz : Supply Z) (cz : Cauchy Z) : ReadingLevels.Valid (density Z) a b := by
  intro x _
  constructor
  · intro n
    obtain ⟨v,i,h,g⟩ := sz n
    exact ⟨v,i,h,x,rfl,g⟩
  intro k hk
  obtain ⟨n,t⟩ := cz k hk
  exact ⟨n,fun _ _ h g => t _ _ (drop h) (drop g)⟩

theorem supplied (sz : Supply Z) : EndpointTest.Supplied (P Z) a b :=
  fun x _ _ => supply (edge x Z) (fixed x) sz

theorem pointwise (sz : Supply Z) (cz : Cauchy Z) : LevelPoint.Pointwise (P Z) (density Z) a b := by
  intro L U c lo hi
  obtain ⟨⟨p,lp⟩,⟨q,uq⟩⟩ := OutputAudit.bounded lo hi
  obtain ⟨sx,cx,e⟩ := CanonicalCut.realize c lp uq
  obtain ⟨⟨l0,vl0⟩,⟨u0,wu0⟩⟩ := CleanCut.inhabited sz cz
  let X := CanonicalCut.name L U
  let M := product X Z
  have sm : Supply M := supply (center _ _) sx sz
  have pairL (l u : Value) (vl : Lower Z l) (wu : Upper Z u) (x : Value) (nx : ¬U x) :
      Bracket False (constant x) (atPoint (P Z) x) X M l u := by
    apply bracket (edge x Z) (center X Z) (fixed x) sx sz (stable x) cx cz vl wu
    apply PositiveComparison.closed (stable x) cx
    rintro ⟨k,hk,n,t⟩
    exact nx ((e x).2.mp ⟨k,hk,n,fun _ h => t _ _ h ⟨n,Nat.le_refl _,rfl⟩⟩)
  have pairR (l u : Value) (vl : Lower Z l) (wu : Upper Z u) (x : Value) (nx : ¬L x) :
      Bracket False X M (constant x) (atPoint (P Z) x) l u := by
    apply bracket (center X Z) (edge x Z) sx (fixed x) sz cx (stable x) cz vl wu
    apply PositiveComparison.closed cx (stable x)
    rintro ⟨k,hk,n,t⟩
    exact nx ((e x).1.mp ⟨k,hk,n,fun _ h => t _ _ ⟨n,Nat.le_refl _,rfl⟩ h⟩)
  refine ⟨_,_,MetricChart.core sz cz,⟨_,vl0⟩,⟨_,wu0⟩,?_,?_,?_⟩
  · rintro l u ⟨k,hk,i,r⟩ ⟨j,hj,t,g⟩
    exact ⟨p,q,lp,uq,fun _ _ _ _ _ => ⟨⟨k,hk,i,fun _ h => r _ (drop h)⟩,
      ⟨j,hj,t,fun _ h => g _ (drop h)⟩⟩⟩
  · intro l vl
    exact ⟨p,q,_,lp,uq,CenterTilt.supplied sx sm l,
      fun x _ _ nx => (CenterTilt.lower (pairL l u0 vl wu0 x nx)
        (CenterTilt.edge _ _ _) (CenterTilt.middle _ _ _)).1,
      fun x _ _ nx => (CenterTilt.lower (pairR l u0 vl wu0 x nx)
        (CenterTilt.middle _ _ _) (CenterTilt.edge _ _ _)).1⟩
  intro u wu
  exact ⟨p,q,_,lp,uq,OrientedCut.supply (CenterTilt.supplied sx sm u),
    fun x _ _ nx => (CenterTilt.upper (pairL l0 u vl0 wu x nx)
      (CenterTilt.edge _ _ _) (CenterTilt.middle _ _ _)).1,
    fun x _ _ nx => (CenterTilt.upper (pairR l0 u vl0 wu x nx)
      (CenterTilt.middle _ _ _) (CenterTilt.edge _ _ _)).1⟩

#print axioms valid
#print axioms supplied
#print axioms pointwise

theorem unit (sz : Supply Z) (cz : Cauchy Z) (bar : GaugeBar.Bar (atom 0) (atom 1)) :
    ∀ p, (Lower (ReadingLevels.rows (density Z) (atom 0) (atom 1)) p ↔ Lower Z p) ∧
      (Upper (ReadingLevels.rows (density Z) (atom 0) (atom 1)) p ↔ Upper Z p) := by
  have ab : lt (atom 0) (atom 1) := positive 0
  obtain ⟨_,_,_,e⟩ := LevelPoint.reverse ab bar (valid sz cz) (supplied sz) (pointwise sz cz)
  have ci := fun x => compare (edge x Z) (edge x Z) (fixed x) (stable x) sz cz ⟨stable x,stable x⟩
  have c : Cauchy (GaugeWindow.increment (P Z) (atom 0) (atom 1)) :=
    PrimitiveIncrement.below (ci _) (ci _)
  have s : Supply (GaugeWindow.increment (P Z) (atom 0) (atom 1)) :=
    PrimitiveIncrement.supply (supply (edge _ Z) (fixed _) sz) (supply (edge _ Z) (fixed _) sz)
  have eq := (RelationalTail.same_iff s sz c cz).mpr (JoinAudit.exact_enough s sz c cz (by
    intro n
    obtain ⟨z,t⟩ := sz n
    have w (x : Value) := (edge x Z).pack n x z ⟨n,Nat.le_refl _,rfl⟩ t
    refine ⟨_,z,PrimitiveIncrement.late.mpr ⟨_,_,w (atom 1),w (atom 0),rfl⟩,t,?_⟩
    dsimp only [add,AdjacentSplice.plus,OrientedCut.neg,mul,atom]
    rw [Int.one_mul,Int.one_mul,zeroTimes,Int.neg_zero,zeroTimes,Int.add_zero,slide]))
  intro p
  have g := FixedSorted.both s sz eq p
  exact ⟨(e p).1.trans g.1,(e p).2.trans g.2⟩

#print axioms unit
end RealLinear
