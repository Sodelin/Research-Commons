import PolygonSparseEndpoint1025
import FixedSorted
set_option autoImplicit false
namespace VectorRelationalLimit1025
open ModulusZone (Value)
open PlanarFTC (Vector Box)
open SegmentMesh (coord)
open RelationalTail (Family Late Cauchy Supply Lower Upper)
open NamedGraph (Agree)
open SignedOrderCore PairArithmetic
open MixedMesh (stage)
open PolygonMesh (Path)
open StepMesh (Grid)
open PolygonChord (Read)

def VectorFamily := Nat → Vector → Prop

def VLate (F : VectorFamily) (n : Nat) (x : Vector) :=
  ∃ m, n≤m ∧ F m x

def VSupply (F : VectorFamily) := ∀ n, ∃ x, VLate F n x

def VClose (F G : VectorFamily) :=
  ∀ k : Int, 0<k → ∃ n, ∀ x y, VLate F n x → VLate G n y → Box k x y

def VWitness (F G : VectorFamily) :=
  ∀ k : Int, 0<k → ∀ n, ∃ x y, VLate F n x ∧ VLate G n y ∧ Box k x y

def coordinate (F : VectorFamily) (i : Bool) : Family :=
  fun n r => ∃ x, F n x ∧ r=coord i x

private theorem weaken {F : VectorFamily} {n m : Nat} {x : Vector}
    (e : n≤m) (f : VLate F m x) : VLate F n x := by
  obtain ⟨j,jm,z⟩ := f
  exact ⟨j,Nat.le_trans e jm,z⟩

private theorem flip {x y : Vector} {k : Int} (h : Box k x y) : Box k y x :=
  ⟨⟨h.1.2,h.1.1⟩,⟨h.2.2,h.2.1⟩⟩

private theorem join {x y z : Vector} {k : Int}
    (a : Box (2*k) x y) (b : Box (2*k) y z) : Box k x z :=
  ⟨TubeAtlas.near_join a.1 b.1,TubeAtlas.near_join a.2 b.2⟩

private theorem component {x y : Vector} {k : Int} (i : Bool) (h : Box k x y) :
    MovingWindow.Near k (coord i x) (coord i y) := by
  cases i
  · exact h.2
  · exact h.1

variable {F G : VectorFamily}

/-- A cofinal supply of close pairs identifies the two completed vector
    readouts when each family is internally Cauchy. This is about families
    of readings, not a preselected rational endpoint. -/
theorem dense_witness (p : VClose F F) (q : VClose G G) (w : VWitness F G) :
    VClose F G := by
  intro k hk
  have h2 := mulPos (positive 1) hk
  have h4 := mulPos (positive 1) h2
  obtain ⟨i,a⟩ := p _ h2
  obtain ⟨j,b⟩ := q _ h4
  obtain ⟨u,v,U,V,X⟩ := w _ h4 (i+j)
  refine ⟨i+j,fun x y x' y'=>?_⟩
  have if' := Nat.le_add_right i j
  have jf' := Nat.le_add_left j i
  exact join (a x u (weaken if' x') (weaken if' U))
    (join X (b v y (weaken jf' V) (weaken jf' y')))

theorem relational (h : VClose F G) (i : Bool) :
    Agree (coordinate F i) (coordinate G i) := by
  constructor <;> intro k hk <;> obtain ⟨n,r⟩ := h k hk
  · refine ⟨n,?_⟩
    rintro _ _ ⟨j,j',u,fu,rfl⟩ ⟨l,l',v,gv,rfl⟩
    exact (component i (r u v ⟨j,j',fu⟩ ⟨l,l',gv⟩)).2
  · refine ⟨n,?_⟩
    rintro _ _ ⟨l,l',v,gv,rfl⟩ ⟨j,j',u,fu,rfl⟩
    exact (component i (r u v ⟨j,j',fu⟩ ⟨l,l',gv⟩)).1

theorem cofinal_iff (p : VClose F F) (q : VClose G G)
    (sf : VSupply F) (sg : VSupply G) : VWitness F G ↔ VClose F G := by
  refine ⟨dense_witness p q,?_⟩
  intro h k hk m
  obtain ⟨n,r⟩ := h k hk
  obtain ⟨u,hu⟩ := sf (n+m)
  obtain ⟨v,hv⟩ := sg (n+m)
  exact ⟨u,v,weaken (Nat.le_add_left m n) hu,weaken (Nat.le_add_left m n) hv,
    r _ _ (weaken (Nat.le_add_right n m) hu) (weaken (Nat.le_add_right n m) hv)⟩

/-- Reading both coordinates as cuts loses no information about agreement
    of the genuinely paired vector observations. -/
theorem coordinate_iff : VClose F G ↔ ∀ i, Agree (coordinate F i) (coordinate G i) := by
  refine ⟨relational,?_⟩
  intro h k hk
  obtain ⟨n,l⟩ := NamedContinuity.close_of_agree (h true) hk
  obtain ⟨m,r⟩ := NamedContinuity.close_of_agree (h false) hk
  refine ⟨n+m,?_⟩
  rintro x y ⟨j,hj,hx⟩ ⟨i,hi,hy⟩
  have jn := Nat.le_trans (Nat.le_add_right n m) hj
  have in' := Nat.le_trans (Nat.le_add_right n m) hi
  have jm := Nat.le_trans (Nat.le_add_left m n) hj
  have im := Nat.le_trans (Nat.le_add_left m n) hi
  exact ⟨l _ _ ⟨j,jn,x,hx,rfl⟩ ⟨i,in',y,hy,rfl⟩,
    r _ _ ⟨j,jm,x,hx,rfl⟩ ⟨i,im,y,hy,rfl⟩⟩

private theorem mapped_supply (s : VSupply F) (i : Bool) : Supply (coordinate F i) := by
  intro n
  obtain ⟨x,m,e,h⟩ := s n
  exact ⟨coord i x,m,e,x,h,rfl⟩

theorem witness_cuts (p : VClose F F) (q : VClose G G) (w : VWitness F G)
    (s : VSupply F) (t : VSupply G) (i : Bool) (v : Value) :
    (Lower (coordinate F i) v ↔ Lower (coordinate G i) v) ∧
    (Upper (coordinate F i) v ↔ Upper (coordinate G i) v) :=
  FixedSorted.both (mapped_supply s i) (mapped_supply t i)
    (relational (dense_witness p q w) i) v

def pathReads (s : Int) {a b : Value} {x y : Vector} (P : Path a b x y) :
    VectorFamily := fun i u=>∃ g : Grid (stage i) a b, Read s P g u

theorem path_coordinate (s : Int) {a b : Value} {x y : Vector} (P : Path a b x y)
    (i : Bool) (n : Nat) (r : Value) :
    coordinate (pathReads s P) i n r ↔ PolygonChord.sums s i P n r := by
  constructor
  · rintro ⟨u,⟨g,h⟩,rfl⟩
    exact ⟨g,u,h,rfl⟩
  · rintro ⟨g,u,h,rfl⟩
    exact ⟨u,⟨g,h⟩,rfl⟩

private theorem stage_le {i j : Nat} (h : i≤j) : stage i≤stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,PairArithmetic.inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

variable {a b : Value} {x y : Vector} {s : Int} {P : Path a b x y}

theorem path_stable (h : PolygonMesh.Smooth P) :
    VSupply (pathReads s P) ∧ VClose (pathReads s P) (pathReads s P) := by
  constructor
  · intro n
    obtain ⟨g⟩ := StepMesh.supply (weak (PolygonMesh.ordered P)) (stage n)
    obtain ⟨v,e⟩ := PolygonChord.allGrids (PolygonMesh.continuous P h s true) (positive n) g
    exact ⟨v,n,Nat.le_refl _,g,e⟩
  · intro k hk
    obtain ⟨m,hm,e⟩ := PolygonChord.convergence P h s hk
    obtain ⟨n,hn⟩ := oneRep hm
    change m=stage n at hn
    refine ⟨n,?_⟩
    rintro u v ⟨i,ni,g,pg⟩ ⟨j,nj,h,qh⟩
    exact e (stage i) (stage j) (hn.symm ▸ stage_le ni) (hn.symm ▸ stage_le nj) g h u v pg qh

theorem represented_path_cuts (sm : PolygonMesh.Smooth P) (st : VClose G G)
    (su : VSupply G) (w : VWitness (pathReads s P) G) (i : Bool) (v : Value) :
    (Lower (PolygonChord.sums s i P) v ↔ Lower (coordinate G i) v) ∧
    (Upper (PolygonChord.sums s i P) v ↔ Upper (coordinate G i) v) := by
  obtain ⟨a,b⟩ := path_stable (s:=s) sm
  have e := witness_cuts b st w a su i v
  have late (n : Nat) (u : Value) :
      Late (PolygonChord.sums s i P) n u ↔ Late (coordinate (pathReads s P) i) n u := by
    constructor
    · rintro ⟨m,p,q⟩
      exact ⟨m,p,(path_coordinate s P i m u).mpr q⟩
    · rintro ⟨m,p,q⟩
      exact ⟨m,p,(path_coordinate s P i m u).mp q⟩
  constructor
  · apply Iff.trans _ e.1
    constructor <;> rintro ⟨k,hk,n,r⟩
    · exact ⟨k,hk,n,fun u h=>r u ((late n u).mpr h)⟩
    · exact ⟨k,hk,n,fun u h=>r u ((late n u).mp h)⟩
  · apply Iff.trans _ e.2
    constructor <;> rintro ⟨k,hk,n,r⟩
    · exact ⟨k,hk,n,fun u h=>r u ((late n u).mpr h)⟩
    · exact ⟨k,hk,n,fun u h=>r u ((late n u).mp h)⟩

#print axioms cofinal_iff
#print axioms coordinate_iff
#print axioms path_coordinate
#print axioms path_stable
#print axioms represented_path_cuts
#print axioms dense_witness
#print axioms relational
#print axioms witness_cuts
end VectorRelationalLimit1025
