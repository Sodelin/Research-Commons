import VectorRelationalLimit1025
import FiniteScalarModulus
import FiniteModulusSum
set_option autoImplicit false
namespace VectorLinearReadout1030
open ModulusZone (Value)
open PlanarFTC (Vector Box)
open MovingWindow (Near atom)
open EndpointMotion (add)
open RealLinear (mul)
open RelationalTail (Family Late Supply Lower Upper)
open NamedGraph (Agree)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic
open VectorRelationalLimit1025 (VectorFamily VClose VSupply VWitness)
variable {F G : VectorFamily} {x y : Vector} {k : Int}

def dot (p x : Vector) : Value := add (mul x.1 p.1) (mul x.2 p.2)
def read (p : Vector) (F : VectorFamily) : Family := fun n r=>∃ x, F n x ∧ r=dot p x

private theorem sumNear {u v x y : Value} (l : Near (2*k) u v) (r : Near (2*k) x y) :
    Near k (add u x) (add v y) := by
  have a : Near (2*k) (add u x) (add v x) :=
    ⟨fun e=>l.1 ((FamilyFTC.shiftSep _ _ _ _).mp e),
      fun e=>l.2 ((FamilyFTC.shiftSep _ _ _ _).mp e)⟩
  have b : Near (2*k) (add v x) (add v y) := by
    have commV (p q : Value) : add p q = add q p := by
      unfold add AdjacentSplice.plus
      congr 1
      · exact comm _ _
      · exact timesComm _ _
    rw [commV v x,commV v y]
    exact ⟨fun e=>r.1 ((FamilyFTC.shiftSep _ _ _ _).mp e),
      fun e=>r.2 ((FamilyFTC.shiftSep _ _ _ _).mp e)⟩
  exact TubeAtlas.near_join a b

private theorem stage_lower (i j : Nat) : Int.ofNat i+1≤Int.ofNat (i+j)+1 := by
  apply orderJoin _ (refl _)
  have e : Int.ofNat i + Int.ofNat j=Int.ofNat (i+j) := rfl
  rw [←e]
  have h := orderJoin (refl (Int.ofNat i)) (show (0:Int)≤Int.ofNat j from Int.NonNeg.mk _)
  rwa [Int.add_zero] at h

private theorem dot_control (p : Vector) (hk : 0<k) :
    ∃ n : Int, 0<n ∧ ∀ x y, Box n x y → Near k (dot p x) (dot p y) := by
  have h2 := mulPos (positive 1) hk
  obtain ⟨i,f⟩ := FiniteScalarModulus.scalar p.1 _ h2
  obtain ⟨j,g⟩ := FiniteScalarModulus.scalar p.2 _ h2
  refine ⟨Int.ofNat (i+j)+1,by exact positive (i+j),?_⟩
  intro x y h
  have a := FiniteModulusSum.monotone (positive i) (stage_lower i j) h.1
  have b := FiniteModulusSum.monotone (positive j) (Nat.add_comm j i ▸ stage_lower j i) h.2
  exact sumNear (f _ _ a) (g _ _ b)

theorem transport (p : Vector) (h : VClose F G) : Agree (read p F) (read p G) := by
  constructor <;> intro k hk <;> obtain ⟨j,hj,d⟩ := dot_control p hk <;> obtain ⟨n,q⟩ := h j hj
  · refine ⟨n,?_⟩
    rintro _ _ ⟨i,ni,x,hx,rfl⟩ ⟨j,nj,y,hy,rfl⟩
    exact (d x y (q x y ⟨i,ni,hx⟩ ⟨j,nj,hy⟩)).2
  · refine ⟨n,?_⟩
    rintro _ _ ⟨j,nj,y,hy,rfl⟩ ⟨i,ni,x,hx,rfl⟩
    exact (d x y (q x y ⟨i,ni,hx⟩ ⟨j,nj,hy⟩)).1

private theorem readSupply (p : Vector) (s : VSupply F) : Supply (read p F) := by
  intro n
  obtain ⟨x,i,ni,h⟩ := s n
  exact ⟨dot p x,i,ni,x,h,rfl⟩

theorem cut_tests (p : Vector) (h : VClose F G) (s : VSupply F) (t : VSupply G) (r : Value) :
    (Lower (read p F) r ↔ Lower (read p G) r) ∧ (Upper (read p F) r ↔ Upper (read p G) r) :=
  FixedSorted.both (readSupply p s) (readSupply p t) (transport p h) r

private theorem standard (x : Vector) (i : Bool) :
    Same (dot (if i then (atom 1,atom 0) else (atom 0,atom 1)) x) (SegmentMesh.coord i x) := by
  have rightOne (v : Int) : v*1=v := (timesComm v 1).trans (Int.one_mul v)
  cases i <;> dsimp [dot,SegmentMesh.coord,atom,mul,add,AdjacentSplice.plus,Same] <;>
    simp only [Int.mul_zero,zeroTimes,rightOne,Int.add_zero]
  · rw [comm 0 (x.2.v*x.1.d),Int.add_zero]
    exact slide _ _ _
  · exact (slide _ _ _).trans (congrArg _ (timesComm _ _))

theorem all_linear_iff :
    VClose F G ↔ ∀ p : Vector, Agree (read p F) (read p G) := by
  refine ⟨fun h p=>transport p h,?_⟩
  intro h
  apply VectorRelationalLimit1025.coordinate_iff.mpr
  intro i
  let p : Vector := if i then (atom 1,atom 0) else (atom 0,atom 1)
  have link := h p
  constructor <;> intro j hj
  · obtain ⟨n,f⟩ := link.1 j hj
    refine ⟨n,?_⟩
    rintro _ _ ⟨l,nl,u,hu,rfl⟩ ⟨m,nm,v,hv,rfl⟩ bad
    exact f _ _ ⟨l,nl,u,hu,rfl⟩ ⟨m,nm,v,hv,rfl⟩
      (GaugeReplay.carrySep (standard v i).symm (standard u i).symm bad)
  · obtain ⟨n,f⟩ := link.2 j hj
    refine ⟨n,?_⟩
    rintro _ _ ⟨l,nl,u,hu,rfl⟩ ⟨m,nm,v,hv,rfl⟩ bad
    exact f _ _ ⟨l,nl,u,hu,rfl⟩ ⟨m,nm,v,hv,rfl⟩
      (GaugeReplay.carrySep (standard v i).symm (standard u i).symm bad)

/-- After a cofinal comparison to a represented target, comparison of
    actual contour sums is exact in every rational linear readout. -/
theorem contour_linear_cuts {a b : Value} {x y : Vector} {s : Int}
    {P : PolygonMesh.Path a b x y} (sm : PolygonMesh.Smooth P)
    (st : VClose G G) (su : VSupply G)
    (w : VWitness (VectorRelationalLimit1025.pathReads s P) G) (p : Vector) (r : Value) :
    (Lower (read p (VectorRelationalLimit1025.pathReads s P)) r ↔ Lower (read p G) r) ∧
    (Upper (read p (VectorRelationalLimit1025.pathReads s P)) r ↔ Upper (read p G) r) := by
  obtain ⟨ps,pc⟩ := VectorRelationalLimit1025.path_stable (s:=s) sm
  exact cut_tests p (VectorRelationalLimit1025.dense_witness pc st w) ps su r

#print axioms contour_linear_cuts
#print axioms transport
#print axioms cut_tests
#print axioms all_linear_iff
end VectorLinearReadout1030
