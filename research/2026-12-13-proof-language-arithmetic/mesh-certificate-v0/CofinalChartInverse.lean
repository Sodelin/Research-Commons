import MonotoneMeshBudget
import IntrinsicPolynomialSubstitution
import RepresentedAffinePullCut
import FiniteUniformCover
set_option autoImplicit false
namespace CofinalChart
open ModulusZone (Value)
open CutHost (Point less)
open ClosureTag (Inside)
open CutAudit (lt)
open WindowSlope (le)
open SignedOrderCore PairArithmetic
open MovingWindow (atom Near)
open RealGrid (guess)
open RelationalTail (Family Late Supply Sep lower_cutoff)
open NamedGraph (Agree)
open CalibrationCharacterization (Ready)
open NamedWindowTransfer (restrict)
open MixedMesh (stage)
open Spike.Stack (transV)
variable {a b x y : Value} {f : Value→Value} {X Y Z : Point}

/-- Just rational finite geometry: an expanding, strictly monotone chart
    with independently cofinal distortion ranks in both directions.
    No global choice of either rank function is assumed. -/
structure Chart (f : Value→Value) (a b : Value) where
  ordered : le a b
  weak_order : ∀ x y,le a x → le x y → le y b → le (f x) (f y)
  strict_order : ∀ x y,le a x → lt x y → le y b → lt (f x) (f y)
  forward_modulus : ∀ j : Int, 0<j → ∃ k : Int, 0<k ∧
    ∀ x y, le a x → lt x y → le y b → Sep j (f x) (f y) → Sep k x y
  inverse_modulus : ∀ j : Int, 0<j → ∃ k : Int, 0<k ∧
    ∀ x y, le a x → le y b → Sep j x y → Sep k (f x) (f y)

def Bounded (a b : Value) (x : Value) := le a x ∧ le x b

theorem upper (c : Chart f a b) {j : Int} (hj : 0<j) :
    ∃ k : Int,0<k ∧ ∀ x y, Bounded a b x → Bounded a b y →
      Near k x y → Near j (f x) (f y) := by
  obtain ⟨k,hk,K⟩ := c.forward_modulus j hj
  refine ⟨k,hk,?_⟩
  have source {x y : Value} (hx : Bounded a b x) (hy : Bounded a b y)
      (e : Sep j (f x) (f y)) : lt x y := by
    by_cases q : x.v*y.d<y.v*x.d
    · exact q
    exact False.elim (noLt (c.weak_order y x hy.1 (order q) hx.2) (RelationalTail.pos hj e))
  intro x y hx hy p
  exact ⟨fun e=>p.1 (K x y hx.1 (source hx hy e) hy.2 e),
    fun e=>p.2 (K y x hy.1 (source hy hx e) hx.2 e)⟩

def image (f : Value→Value) (a b : Value) (X : Point) : Family :=
  fun n w=>∃ x,restrict a b X n x ∧ w=f x

theorem image_late {n : Nat} {v : Value} :
    Late (image f a b X) n v ↔ ∃ x,Late (restrict a b X) n x ∧ v=f x := by
  constructor
  · rintro ⟨i,ni,x,p,rfl⟩
    exact ⟨x,⟨i,ni,p⟩,rfl⟩
  · rintro ⟨x,⟨i,ni,p⟩,rfl⟩
    exact ⟨i,ni,x,p,rfl⟩

theorem image_ready (c : Chart f a b) (h : Inside a b X) : Ready (image f a b X) := by
  have d := IntrinsicPolynomialSubstitution.inside_supply c.ordered h
  refine ⟨fun n=>let ⟨x,e⟩ := d n; ⟨f x,image_late.mpr ⟨x,e,rfl⟩⟩,?_⟩
  intro j hj
  obtain ⟨k,hk,K⟩ := upper c hj
  obtain ⟨n,p⟩ := (RealGrid.ready X).2 k hk
  refine ⟨n,?_⟩
  rintro _ _ ⟨i,ni,u,⟨g,ua,ub⟩,rfl⟩ ⟨r,nr,v,⟨h,va,vb⟩,rfl⟩
  exact (K u v ⟨ua,ub⟩ ⟨va,vb⟩
    ⟨p v u ⟨r,nr,h⟩ ⟨i,ni,g⟩,p u v ⟨i,ni,g⟩ ⟨r,nr,h⟩⟩).2

def forward (c : Chart f a b) (X : Point) (h : Inside a b X) : Point :=
  CutHost.value (CleanCut.cut (image_ready c h).1 (image_ready c h).2)

theorem forward_guess (c : Chart f a b) (h : Inside a b X) :
    Agree (guess (forward c X h)) (image f a b X) := by
  have p := RealGrid.ready (forward c X h)
  have q := image_ready c h
  exact (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (fun v=>(RealGrid.tests (forward c X h) v).1)

private theorem width {u v : Value} (h : lt u v) : Sep (u.d*v.d) u v := by
  have p := scale (mulPos u.pos v.pos) (show 1≤v.v*u.d-u.v*v.d from (gap _ _).mp h)
  rw [timesComm _ 1,Int.one_mul] at p
  exact p

theorem forward_inside (c : Chart f a b) (h : Inside a b X) :
    Inside (f a) (f b) (forward c X h) := by
  constructor
  · intro q p
    refine ⟨_,mulPos q.pos (f a).pos,0,?_⟩
    rintro _ ⟨_,_,x,⟨_,l,r⟩,rfl⟩
    exact CutMesh.right (mulPos q.pos (f a).pos)
      (c.weak_order a x (refl _) l r) (width p)
  · intro q p
    refine ⟨_,mulPos (f b).pos q.pos,0,?_⟩
    rintro _ ⟨_,_,x,⟨_,l,r⟩,rfl⟩
    exact CutMesh.left (mulPos (f b).pos q.pos)
      (c.weak_order x b l r (refl _)) (width p)

theorem preserves (c : Chart f a b) (h : Inside a b X) (v : Inside a b Y) (e : less X Y) :
    less (forward c X h) (forward c Y v) := by
  obtain ⟨z,u,l⟩ := e
  have za : le a z := order (fun q=>X.core.apart z (h.1 z q) u)
  have zb : le z b := order (fun q=>Y.core.apart z l (v.2 z q))
  refine ⟨f z,?_,?_⟩
  · obtain ⟨j,hj,n,g⟩ := RealGrid.upper u
    obtain ⟨k,hk,K⟩ := c.inverse_modulus j hj
    refine ⟨k,hk,n,?_⟩
    rintro _ ⟨i,ni,x,⟨p,ax,xb⟩,rfl⟩
    exact K x z ax zb (g x ⟨i,ni,p⟩)
  · obtain ⟨j,hj,n,g⟩ := RealGrid.lower l
    obtain ⟨k,hk,K⟩ := c.inverse_modulus j hj
    refine ⟨k,hk,n,?_⟩
    rintro _ ⟨i,ni,x,⟨p,ax,xb⟩,rfl⟩
    exact K z x za xb (g x ⟨i,ni,p⟩)

/-- Every in-range rational target has a bracket in the rational source at
    any requested finite resolution. Decisions compare rational codes only. -/
theorem bracket (c : Chart f a b) (k : Int) {z : Value} (l : le (f a) z) (r : le z (f b)) :
    ∃ x y,Bounded a b x ∧ Bounded a b y ∧ le x y ∧ le (f x) z ∧ le z (f y) ∧ ¬Sep k x y := by
  let Q := fun x y=>∀ z,le (f x) z → le z (f y) →
    ∃ x y,Bounded a b x ∧ Bounded a b y ∧ le x y ∧ le (f x) z ∧ le z (f y) ∧ ¬Sep k x y
  have q : Q a b := JumpBand.mesh c.ordered k Q
    (fun x y ax xy yb fine z lo hi=>⟨x,y,⟨ax,transV xy yb⟩,⟨transV ax xy,yb⟩,xy,lo,hi,fine⟩)
    (fun x y w l r z lo hi=>by
      by_cases p : z.v*(f y).d < (f y).v*z.d
      · exact l z lo (weak p)
      exact r z (order p) hi)
  exact q z l r

theorem approximate (c : Chart f a b) {j : Int} (hj : 0<j) {z : Value}
    (l : le (f a) z) (r : le z (f b)) : ∃ x,Bounded a b x ∧ Near j (f x) z := by
  obtain ⟨k,hk,K⟩ := c.forward_modulus j hj
  obtain ⟨x,y,bx,by',xy,lo,hi,fine⟩ := bracket c k l r
  refine ⟨x,bx,?_⟩
  constructor
  · intro e
    have f' := CutMesh.right hj hi e
    have l : lt x y := by
      by_cases p : x.v*y.d<y.v*x.d
      · exact p
      exact False.elim (noLt (c.weak_order y x by'.1 (order p) bx.2) (RelationalTail.pos hj f'))
    exact fine (K x y bx.1 l by'.2 f')
  · exact fun e=>noLt lo (RelationalTail.pos hj e)

def inverseName (f : Value→Value) (a b : Value) (Z : Point) : Family := fun n x=>
  Bounded a b x ∧ ∃ z,restrict (f a) (f b) Z n z ∧ Near (stage n) (f x) z

private theorem stage_le {i n : Nat} (p : i≤n) : stage i≤stage n := by
  have t : Int.ofNat i≤Int.ofNat n := by
    induction p with
    | refl => exact refl _
    | @step j _ ih => exact tri ih (weak (show Int.ofNat j<Int.ofNat j+1 from refl _))
  exact orderJoin t (refl _)

theorem approximate_late {n : Nat} {x : Value} (h : Late (inverseName f a b Z) n x) :
    Bounded a b x ∧ ∃ z,Late (guess Z) n z ∧ Near (stage n) (f x) z := by
  obtain ⟨i,ni,b,z,⟨g,_,_⟩,q⟩ := h
  exact ⟨b,z,⟨i,ni,g⟩,FiniteModulusSum.monotone (positive n) (stage_le ni) q⟩

theorem inverse_ready (c : Chart f a b) (h : Inside (f a) (f b) Z) :
    Ready (inverseName f a b Z) := by
  have d := IntrinsicPolynomialSubstitution.inside_supply
    (c.weak_order a b (refl _) c.ordered (refl _)) h
  refine ⟨?_,?_⟩
  · intro n
    obtain ⟨z,i,ni,g,a,b⟩ := d n
    obtain ⟨x,p,q⟩ := approximate c (positive i) a b
    exact ⟨x,i,ni,p,z,⟨g,a,b⟩,q⟩
  · intro j hj
    obtain ⟨J,hJ,K⟩ := c.inverse_modulus j hj
    have j2 : 0<2*J := mulPos (positive 1) hJ
    have j4 : 0<2*(2*J) := mulPos (positive 1) j2
    obtain ⟨i,e⟩ := oneRep j4
    change 2*(2*J)=stage i at e
    obtain ⟨n,k⟩ := (RealGrid.ready Z).2 _ j4
    refine ⟨i+n,?_⟩
    intro x y hx hy bad
    obtain ⟨xi,xin,bx,zx,⟨fg,_,_⟩,px⟩ := hx
    obtain ⟨yi,yin,by',wy,⟨fy,_,_⟩,py⟩ := hy
    have az := Nat.le_trans (Nat.le_add_left n i) xin
    have bz := Nat.le_trans (Nat.le_add_left n i) yin
    have r : Near (2*(2*J)) zx wy :=
      ⟨k _ _ ⟨yi,bz,fy⟩ ⟨xi,az,fg⟩,k _ _ ⟨xi,az,fg⟩ ⟨yi,bz,fy⟩⟩
    have l := FiniteModulusSum.monotone j4 (e.symm ▸ stage_le (Nat.le_trans (Nat.le_add_right i n) xin)) px
    have q := FiniteModulusSum.monotone j4 (e.symm ▸ stage_le (Nat.le_trans (Nat.le_add_right i n) yin)) py
    have jj : 2*J≤2*(2*J) := by
      rw [show (2:Int)*(2*J)=(1+1)*(2*J) from rfl,distributeLeft 1 1,Int.one_mul]
      exact (FiniteModulusSum.int_sum _ _ j2 j2).1
    have s := TubeAtlas.near_join (TubeAtlas.near_join l r)
      (FiniteModulusSum.monotone j2 jj (show Near (2*(2*J)) wy (f y) from ⟨q.2,q.1⟩))
    exact s.2 (K y x by'.1 bx.2 bad)

def inverse (c : Chart f a b) (Z : Point) (h : Inside (f a) (f b) Z) : Point :=
  CutHost.value (CleanCut.cut (inverse_ready c h).1 (inverse_ready c h).2)

theorem inverse_guess (c : Chart f a b) (h : Inside (f a) (f b) Z) :
    Agree (guess (inverse c Z h)) (inverseName f a b Z) := by
  have p := RealGrid.ready (inverse c Z h)
  have q := inverse_ready c h
  exact (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    (fun v=>(RealGrid.tests (inverse c Z h) v).1)

theorem inverse_inside (c : Chart f a b) (h : Inside (f a) (f b) Z) : Inside a b (inverse c Z h) := by
  constructor
  · intro q p
    refine ⟨_,mulPos q.pos a.pos,0,?_⟩
    intro v hv
    exact CutMesh.right (mulPos q.pos a.pos) (approximate_late hv).1.1 (width p)
  · intro q p
    refine ⟨_,mulPos b.pos q.pos,0,?_⟩
    intro v hv
    exact CutMesh.left (mulPos b.pos q.pos) (approximate_late hv).1.2 (width p)

theorem onto (c : Chart f a b) (h : Inside (f a) (f b) Z) :
    CutHost.Same (forward c (inverse c Z h) (inverse_inside c h)) Z := by
  let X := inverse c Z h
  let F := image f a b X
  have p := image_ready c (inverse_inside c h)
  have q := RealGrid.ready Z
  have e : Agree F (guess Z) := by
    apply (RelationalTail.same_iff p.1 q.1 p.2 q.2).mpr
    apply (JoinAudit.close_iff p.1 q.1 p.2 q.2).mp
    intro n j hj
    obtain ⟨i,ii⟩ := oneRep hj
    change j=stage i at ii
    obtain ⟨m,A⟩ := RepresentedAffinePullCut.eventually_guess (inverse_ready c h).1 (inverse_guess c h) n
    let r := (m+n)+i
    obtain ⟨x,hx⟩ := (inverse_ready c h).1 r
    obtain ⟨w,z,hz,s⟩ := approximate_late hx
    have hm : m≤r := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    have hn : n≤r := Nat.le_trans (Nat.le_add_left n m) (Nat.le_add_right _ _)
    have hi : i≤r := Nat.le_add_left _ _
    have S : Near j (f x) z := FiniteModulusSum.monotone hj (ii.symm ▸ stage_le hi) s
    exact ⟨f x,z,image_late.mpr ⟨x,NamedWindowTransfer.from_late
      (A _ (lower_cutoff hm hx)) w,rfl⟩,lower_cutoff hn hz,S.1,S.2⟩
  intro z
  obtain ⟨A,B⟩ := FixedSorted.both p.1 q.1 e z
  exact ⟨A.trans (RealGrid.tests Z z).1,B.trans (RealGrid.tests Z z).2⟩

theorem injective (c : Chart f a b) (h : Inside a b X) (v : Inside a b Y)
    (e : CutHost.Same (forward c X h) (forward c Y v)) : CutHost.Same X Y := by
  have F : ¬less (forward c X h) (forward c Y v) := by
    rintro ⟨q,a,z⟩
    exact (forward c X h).core.apart q ((e q).1.mpr z) a
  have G : ¬less (forward c Y v) (forward c X h) := by
    rintro ⟨q,a,z⟩
    exact (forward c Y v).core.apart q ((e q).1.mp z) a
  exact CutHost.tight (fun z=>F (preserves c h v z)) (fun z=>G (preserves c v h z))

theorem returns (c : Chart f a b) (h : Inside a b X) :
    CutHost.Same (inverse c (forward c X h) (forward_inside c h)) X :=
  injective c (inverse_inside c (forward_inside c h)) h (onto c (forward_inside c h))

#print axioms upper
#print axioms image_ready
#print axioms forward_guess
#print axioms forward_inside
#print axioms preserves
#print axioms bracket
#print axioms approximate
#print axioms inverse_ready
#print axioms inverse_guess
#print axioms inverse_inside
#print axioms onto
#print axioms injective
#print axioms returns
end CofinalChart
