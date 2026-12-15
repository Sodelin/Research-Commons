import RepresentedCubeEdges
import FiniteUniformCover
set_option autoImplicit false
namespace RepresentedCubeRoot
open ModulusZone (Value)
open CutHost (Point)
open ClosureTag (Inside)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open MovingWindow (atom Near)
open RelationalTail (Family Supply Late Sep lower_cutoff)
open NamedGraph (Agree)
open CalibrationCharacterization (Ready)
open NamedWindowTransfer (restrict)
open RealGrid (guess)
open MixedMesh (stage)
open CubicTiltFTC (cube)
open CubeWindowGeometry (positive_weak fine_twelve)
open RepresentedCubePoint (bounded)
open Spike.Stack (transV)
variable {Z : Point}
def InRange (Z : Point) := Inside (atom 1) (atom 8) Z

def cubeBracket (k : Int) (z : Value) :=
  ∃ x y,bounded x ∧ bounded y ∧ le x y ∧ le (cube x) z ∧ le z (cube y) ∧ ¬Sep k x y

theorem bracket (k : Int) {z : Value} (a : le (atom 1) z) (b : le z (atom 8)) :
    cubeBracket k z := by
  let Q := fun x y=>∀ z,le (cube x) z → le z (cube y) → cubeBracket k z
  have q : Q (atom 1) (atom 2) := JumpBand.mesh (show le (atom 1) (atom 2) from by
      change (1:Int)≤2; decide) k Q
    (fun x y ax xy yb fine z lo hi=>⟨x,y,⟨ax,transV xy yb⟩,⟨transV ax xy,yb⟩,xy,lo,hi,fine⟩)
    (fun x y w l r z lo hi=>by
      by_cases p : z.v*(cube y).d < (cube y).v*z.d
      · exact l z lo (weak p)
      exact r z (order p) hi)
  exact q z a b

theorem rational_approx (j : Int) (hj : 0<j) {z : Value} (a : le (atom 1) z) (b : le z (atom 8)) :
    ∃ x,bounded x ∧ Near j (cube x) z := by
  obtain ⟨x,y,bx,by',xy,lo,hi,fine⟩ := bracket (12*j) a b
  refine ⟨x,bx,?_⟩
  constructor
  · intro e
    have f := CutMesh.right hj hi e
    have t : lt x y := by
      by_cases p : x.v*y.d<y.v*x.d
      · exact p
      exact False.elim (noLt (positive_weak by'.1 (order p)) (RelationalTail.pos hj f))
    exact fine (fine_twelve hj bx.1 t bx.2 by'.2 f)
  · exact fun e=>noLt lo (RelationalTail.pos hj e)

def rootName (Z : Point) : Family := fun n x=>
  bounded x ∧ ∃ z,restrict (atom 1) (atom 8) Z n z ∧ Near (stage n) (cube x) z

private theorem stage_le {i n : Nat} (p : i≤n) : stage i≤stage n := by
  have t : Int.ofNat i≤Int.ofNat n := by
    induction p with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

theorem approximate_late {n : Nat} {x : Value} (h : Late (rootName Z) n x) :
    bounded x ∧ ∃ z,Late (guess Z) n z ∧ Near (stage n) (cube x) z := by
  obtain ⟨i,ni,b,z,⟨f,_,_⟩,q⟩ := h
  exact ⟨b,z,⟨i,ni,f⟩,FiniteModulusSum.monotone (positive n) (stage_le ni) q⟩

theorem ready (h : InRange Z) : Ready (rootName Z) := by
  have d := IntrinsicPolynomialSubstitution.inside_supply (show le (atom 1) (atom 8) from by
    change (1:Int)≤8; decide) h
  refine ⟨?_,?_⟩
  · intro n
    obtain ⟨z,i,ni,f,a,b⟩ := d n
    obtain ⟨x,p,q⟩ := rational_approx (stage i) (positive i) a b
    exact ⟨x,i,ni,p,z,⟨f,a,b⟩,q⟩
  · intro j hj
    have j2 : 0<2*j := mulPos (positive 1) hj
    have j4 : 0<2*(2*j) := mulPos (positive 1) j2
    obtain ⟨i,e⟩ := oneRep j4
    change 2*(2*j)=stage i at e
    obtain ⟨n,c⟩ := (RealGrid.ready Z).2 _ j4
    refine ⟨i+n,?_⟩
    intro x y hx hy bad
    -- Reuse exactly the paired target guess at both cutoffs.
    obtain ⟨xi,xin,bx,zx,⟨fg,_,_⟩,px⟩ := hx
    obtain ⟨yi,yin,by',wy,⟨fy,_,_⟩,py⟩ := hy
    have az := Nat.le_trans (Nat.le_add_left n i) xin
    have bz := Nat.le_trans (Nat.le_add_left n i) yin
    have r : Near (2*(2*j)) zx wy :=
      ⟨c _ _ ⟨yi,bz,fy⟩ ⟨xi,az,fg⟩,c _ _ ⟨xi,az,fg⟩ ⟨yi,bz,fy⟩⟩
    have l := FiniteModulusSum.monotone j4 (e.symm ▸ stage_le (Nat.le_trans (Nat.le_add_right i n) xin)) px
    have q := FiniteModulusSum.monotone j4 (e.symm ▸ stage_le (Nat.le_trans (Nat.le_add_right i n) yin)) py
    have jj : 2*j≤2*(2*j) := by
      rw [show (2:Int)*(2*j)=(1+1)*(2*j) from rfl,distributeLeft 1 1,Int.one_mul]
      exact (FiniteModulusSum.int_sum _ _ j2 j2).1
    have s := TubeAtlas.near_join (TubeAtlas.near_join l r)
      (FiniteModulusSum.monotone j2 jj (show Near (2*(2*j)) wy (cube y) from ⟨q.2,q.1⟩))
    exact s.2 (RepresentedCubePoint.noncontract hj by'.1 bx.1 bad)

def point (Z : Point) (h : InRange Z) : Point :=
  CutHost.value (CleanCut.cut (ready h).1 (ready h).2)

theorem guess_exact (h : InRange Z) : Agree (guess (point Z h)) (rootName Z) := by
  have p := RealGrid.ready (point Z h)
  have q := ready h
  exact (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (fun v=>(RealGrid.tests (point Z h) v).1)

private theorem width {u v : Value} (h : lt u v) : Sep (u.d*v.d) u v := by
  have p := scale (mulPos u.pos v.pos) (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at p
  exact p

theorem inside (h : InRange Z) : RepresentedCubePoint.InUnit (point Z h) := by
  constructor
  · intro q p
    refine ⟨_,mulPos q.pos (atom 1).pos,0,?_⟩
    intro v hv
    exact CutMesh.right (mulPos q.pos (atom 1).pos) (approximate_late hv).1.1 (width p)
  · intro q p
    refine ⟨_,mulPos (atom 2).pos q.pos,0,?_⟩
    intro v hv
    exact CutMesh.left (mulPos (atom 2).pos q.pos) (approximate_late hv).1.2 (width p)

theorem onto (h : InRange Z) :
    CutHost.Same (RepresentedCubePoint.point (point Z h) (inside h)) Z := by
  let X := point Z h
  let F := RepresentedCubePoint.image X
  have p := RepresentedCubePoint.ready (inside h)
  have q := RealGrid.ready Z
  have e : Agree F (guess Z) := by
    apply (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    apply (JoinAudit.close_iff p.1 q.1 p.2 q.2).mp
    intro n j hj
    obtain ⟨i,ii⟩ := oneRep hj
    change j=stage i at ii
    obtain ⟨m,a⟩ := RepresentedAffinePullCut.eventually_guess (ready h).1 (guess_exact h) n
    let r := (m+n)+i
    obtain ⟨x,hx⟩ := (ready h).1 r
    obtain ⟨w,z,hz,s⟩ := approximate_late hx
    have hm : m≤r := Nat.le_trans (Nat.le_add_right m n) (Nat.le_add_right _ _)
    have hn : n≤r := Nat.le_trans (Nat.le_add_left n m) (Nat.le_add_right _ _)
    have hi : i≤r := Nat.le_add_left _ _
    have S : Near j (cube x) z := FiniteModulusSum.monotone hj (ii.symm ▸ stage_le hi) s
    exact ⟨cube x,z,RepresentedCubePoint.late.mpr ⟨x,NamedWindowTransfer.from_late
      (a _ (lower_cutoff hm hx)) w,rfl⟩,lower_cutoff hn hz,S.1,S.2⟩
  intro z
  obtain ⟨a,b⟩ := FixedSorted.both p.1 q.1 e z
  exact ⟨a.trans (RealGrid.tests Z z).1,b.trans (RealGrid.tests Z z).2⟩

theorem returns {X : Point} (h : RepresentedCubePoint.InUnit X) :
    CutHost.Same (point (RepresentedCubePoint.point X h) (RepresentedCubePoint.inside h)) X := by
  let Y := RepresentedCubePoint.point X h
  let b := RepresentedCubePoint.inside h
  exact (RepresentedCubeReflection.semantic (inside b) h).mp (onto b)

theorem surjective (h : InRange Z) :
    ∃ X : Point, ∃ b : RepresentedCubePoint.InUnit X,
      CutHost.Same (RepresentedCubePoint.point X b) Z :=
  ⟨point Z h,inside h,onto h⟩

#print axioms returns
#print axioms surjective
#print axioms bracket
#print axioms rational_approx
#print axioms ready
#print axioms guess_exact
#print axioms inside
#print axioms onto
end RepresentedCubeRoot
set_option autoImplicit false
namespace RepresentedCubeRootOrder
open CutHost (Point less)
open RepresentedCubeRoot (InRange point inside onto)
variable {U V X : Point}

private theorem pt_trans {A B C : Point}
    (h : CutHost.Same A B) (e : CutHost.Same B C) : CutHost.Same A C :=
  fun p=>⟨(h p).1.trans (e p).1,(h p).2.trans (e p).2⟩

private theorem pt_sym {A B : Point} (h : CutHost.Same A B) : CutHost.Same B A :=
  fun p=>⟨(h p).1.symm,(h p).2.symm⟩

theorem strict (h : InRange U) (b : InRange V) :
    less (point U h) (point V b) ↔ less U V :=
  (RepresentedCubeReflection.exact (inside h) (inside b)).symm.trans
    (AffineOrderIsomorphism.less_congr (onto h) (onto b))

theorem semantic (h : InRange U) (b : InRange V) :
    CutHost.Same (point U h) (point V b) ↔ CutHost.Same U V := by
  constructor
  · intro e
    have p := RepresentedCubePoint.respects (inside h) (inside b) e
    exact pt_trans (pt_sym (onto h)) (pt_trans p (onto b))
  · intro e
    exact (RepresentedCubeReflection.semantic (inside h) (inside b)).mp
      (pt_trans (onto h) (pt_trans e (pt_sym (onto b))))

theorem unique (h : InRange U) (a : RepresentedCubePoint.InUnit X)
    (e : CutHost.Same (RepresentedCubePoint.point X a) U) :
    CutHost.Same X (point U h) :=
  (RepresentedCubeReflection.semantic a (inside h)).mp (pt_trans e (pt_sym (onto h)))

#print axioms strict
#print axioms semantic
#print axioms unique
end RepresentedCubeRootOrder
