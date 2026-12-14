import Init
import Init.Omega
set_option autoImplicit false

namespace DirectTriangleGrid
abbrev Pt := Nat × Nat
abbrev Segment := Pt × Pt

inductive Side where
  | b | d | l
  deriving DecidableEq

structure Occ where
  i : Nat
  j : Nat
  down : Bool
  side : Side
  deriving DecidableEq

def valid (n : Nat) (o : Occ) : Prop :=
  if o.down then o.i+o.j+1<n else o.i+o.j<n

def endpoints (o : Occ) : Segment :=
  match o with
  | ⟨i,j,false,.b⟩ => ((i,j),(i+1,j))
  | ⟨i,j,false,.d⟩ => ((i+1,j),(i,j+1))
  | ⟨i,j,false,.l⟩ => ((i,j+1),(i,j))
  | ⟨i,j,true,.b⟩ => ((i+1,j+1),(i,j+1))
  | ⟨i,j,true,.d⟩ => ((i,j+1),(i+1,j))
  | ⟨i,j,true,.l⟩ => ((i+1,j),(i+1,j+1))

def outer (n : Nat) (o : Occ) : Prop :=
  match o with
  | ⟨_,j,false,.b⟩ => j=0
  | ⟨i,j,false,.d⟩ => i+j+1=n
  | ⟨i,_,false,.l⟩ => i=0
  | ⟨_,_,true,_⟩ => False

-- A square of indices is in explicit bijection with the face indices.
-- Reflect the upper half onto the downward faces. No count or induction
-- over mesh levels is part of either map.
abbrev Square (n : Nat) := {p : Pt // p.1<n ∧ p.2<n}
abbrev Face (n : Nat) := {p : Nat × Nat × Bool // valid n ⟨p.1,p.2.1,p.2.2,.b⟩}

def fromSquare (n : Nat) (q : Square n) : Face n :=
  if h : q.val.1+q.val.2<n then
    ⟨(q.val.1,q.val.2,false),h⟩
  else
    ⟨(n-1-q.val.1,n-1-q.val.2,true),by
      have a := q.property.1
      have b := q.property.2
      simp [valid]
      omega⟩

def toSquare (n : Nat) (f : Face n) : Square n := by
  rcases f with ⟨⟨i,j,b⟩,h⟩
  cases b
  · exact ⟨(i,j),by simp [valid] at h; exact ⟨by omega,by omega⟩⟩
  · exact ⟨(n-1-i,n-1-j),by simp [valid] at h; exact ⟨by omega,by omega⟩⟩

theorem square_roundtrip (n : Nat) (q : Square n) :
    toSquare n (fromSquare n q)=q := by
  rcases q with ⟨⟨i,j⟩,h⟩
  unfold fromSquare
  split
  · rfl
  · have hi : i<n := h.1
    have hj : j<n := h.2
    apply Subtype.ext
    apply Prod.ext
    · change n-1-(n-1-i)=i
      omega
    · change n-1-(n-1-j)=j
      omega

theorem face_roundtrip (n : Nat) (f : Face n) :
    fromSquare n (toSquare n f)=f := by
  rcases f with ⟨⟨i,j,b⟩,h⟩
  cases b
  · have a : i+j<n := h
    simp [fromSquare,toSquare,a]
  · have a : i+j+1<n := h
    have nn : ¬ (n-1-i+(n-1-j)<n) := by omega
    simp [fromSquare,toSquare,nn]
    constructor <;> omega

-- Direct formulas: choose the outside route using the explicit outer test;
-- use this address only for a valid non-outer occurrence.
def rawPartner (o : Occ) : Occ :=
  match o with
  | ⟨i,j,false,.b⟩ => ⟨i,j-1,true,.b⟩
  | ⟨i,j,false,.d⟩ => ⟨i,j,true,.d⟩
  | ⟨i,j,false,.l⟩ => ⟨i-1,j,true,.l⟩
  | ⟨i,j,true,.b⟩ => ⟨i,j+1,false,.b⟩
  | ⟨i,j,true,.d⟩ => ⟨i,j,false,.d⟩
  | ⟨i,j,true,.l⟩ => ⟨i+1,j,false,.l⟩

theorem raw_pair (n : Nat) (o : Occ) (h : valid n o) (hi : ¬outer n o) :
    valid n (rawPartner o) ∧ rawPartner (rawPartner o)=o ∧
      endpoints (rawPartner o)=((endpoints o).2,(endpoints o).1) ∧
      (rawPartner o).down= !o.down := by
  rcases o with ⟨i,j,t,s⟩
  cases t <;> cases s
  · change i+j<n at h
    change j≠0 at hi
    have j' : j-1+1=j := by omega
    refine ⟨?_,?_,?_,rfl⟩
    · change i+(j-1)+1<n
      omega
    · change Occ.mk i (j-1+1) false Side.b = _
      rw [j']
    · change ((i+1,j-1+1),(i,j-1+1))=((i+1,j),(i,j))
      rw [j']
  · change i+j<n at h
    change i+j+1≠n at hi
    refine ⟨?_,rfl,rfl,rfl⟩
    change i+j+1<n
    omega
  · change i+j<n at h
    change i≠0 at hi
    have i' : i-1+1=i := by omega
    refine ⟨?_,?_,?_,rfl⟩
    · change i-1+j+1<n
      omega
    · change Occ.mk (i-1+1) j false Side.l = _
      rw [i']
    · change ((i-1+1,j),(i-1+1,j+1))=((i,j),(i,j+1))
      rw [i']
  · change i+j+1<n at h
    refine ⟨?_,?_,rfl,rfl⟩
    · change i+(j+1)<n
      omega
    · change Occ.mk i (j+1-1) true Side.b = _
      rw [Nat.add_sub_cancel]
  · change i+j+1<n at h
    refine ⟨?_,rfl,rfl,rfl⟩
    change i+j<n
    omega
  · change i+j+1<n at h
    refine ⟨?_,?_,rfl,rfl⟩
    · change (i+1)+j<n
      omega
    · change Occ.mk (i+1-1) j true Side.l = _
      rw [Nat.add_sub_cancel]

def fromBoundary (n k : Nat) (s : Side) : Occ :=
  match s with
  | .b => ⟨k,0,false,.b⟩
  | .d => ⟨k,n-1-k,false,.d⟩
  | .l => ⟨0,k,false,.l⟩

def boundaryIndex (o : Occ) : Nat :=
  match o.side with
  | .l => o.j
  | _ => o.i

theorem boundary_complete (n : Nat) (o : Occ) (h : valid n o) (ho : outer n o) :
    boundaryIndex o<n ∧ fromBoundary n (boundaryIndex o) o.side=o := by
  rcases o with ⟨i,j,t,s⟩
  cases t
  · cases s
    · change i+j<n at h
      change j=0 at ho
      subst j
      exact ⟨by change i<n; omega,rfl⟩
    · change i+j<n at h
      change i+j+1=n at ho
      refine ⟨by change i<n; omega,?_⟩
      change Occ.mk i (n-1-i) false Side.d = _
      have e : n-1-i=j := by omega
      rw [e]
    · change i+j<n at h
      change i=0 at ho
      subst i
      exact ⟨by change j<n; omega,rfl⟩
  · cases s <;> exact False.elim ho

theorem boundary_sound (n k : Nat) (s : Side) (hk : k<n) :
    valid n (fromBoundary n k s) ∧ outer n (fromBoundary n k s) ∧
      boundaryIndex (fromBoundary n k s)=k := by
  cases s
  · exact ⟨by change k+0<n; omega,rfl,rfl⟩
  · refine ⟨?_,?_,rfl⟩
    · change k+(n-1-k)<n
      omega
    · change k+(n-1-k)+1=n
      omega
  · exact ⟨by change 0+k<n; omega,rfl,rfl⟩

-- Coverage is a local cell classification on two certified Euclidean
-- decompositions, including the outer hypotenuse and corners.
theorem cell_coverage (n D i j u v : Nat)
    (hn : 0<n) (hD : 0<D)
    (cut : D*(i+j)+u+v ≤ D*n) :
    (i+j<n ∧ u+v≤D) ∨
    (i+j+1<n ∧ D<u+v) ∨
    (i+j=n ∧ u=0 ∧ v=0 ∧
        ((0<i ∧ valid n ⟨i-1,j,false,.b⟩) ∨
         (0<j ∧ valid n ⟨i,j-1,false,.b⟩))) := by
  have le : i+j≤n := by
    by_cases h : i+j≤n
    · exact h
    · have e := Nat.mul_lt_mul_of_pos_left (show n<i+j by omega) hD
      omega
  by_cases h : i+j<n
  · by_cases h' : u+v ≤ D
    · exact Or.inl ⟨h,h'⟩
    · apply Or.inr
      apply Or.inl
      refine ⟨?_,by omega⟩
      by_cases e : i+j+1<n
      · exact e
      · have bind : n=(i+j)+1 := by omega
        have scale : D*n=D*(i+j)+D := by rw [bind,Nat.mul_add,Nat.mul_one]
        omega
  · have e : i+j=n := by omega
    rw [e] at cut
    apply Or.inr
    apply Or.inr
    refine ⟨e,by omega,by omega,?_⟩
    by_cases hi : 0<i
    · exact Or.inl ⟨hi,by change i-1+j<n; omega⟩
    · exact Or.inr ⟨by omega,by change i+(j-1)<n; omega⟩

-- Each covered point comes with displayed nonnegative integer
-- barycentric weights for the actual face, not just a cell index.
def covers (D X Y : Nat) (o : Occ) : Prop :=
  ∃ a b c : Nat, a+b+c=D ∧
    if o.down then X=D*o.i+a+b ∧ Y=D*o.j+b+c
    else X=D*o.i+b ∧ Y=D*o.j+c

theorem coverage_witness (n D i j u v : Nat) (hn : 0<n) (hD : 0<D)
    (hu : u<D) (hv : v<D) (cut : D*(i+j)+u+v≤D*n) :
    ∃ o : Occ, valid n o ∧ covers D (D*i+u) (D*j+v) o := by
  rcases cell_coverage n D i j u v hn hD cut with ⟨he,hpair⟩|⟨he,hpair⟩|⟨_,rfl,rfl,hor⟩
  · refine ⟨⟨i,j,false,.b⟩,he, D-(u+v),u,v,by omega,?_⟩
    exact ⟨rfl,rfl⟩
  · refine ⟨⟨i,j,true,.b⟩,he, D-v,u+v-D,D-u,by omega,?_⟩
    change (D*i+u=D*i+(D-v)+(u+v-D)) ∧ (D*j+v=D*j+(u+v-D)+(D-u))
    constructor <;> omega
  · rcases hor with ⟨hi,hok⟩|⟨hj,hok⟩
    · refine ⟨⟨i-1,j,false,.b⟩,hok,0,D,0,by omega,?_⟩
      change D*i+0=D*(i-1)+D ∧ D*j+0=D*j+0
      have e : i-1+1=i := by omega
      refine ⟨?_,rfl⟩
      calc
        D*i+0 = D*i := Nat.add_zero _
        _ = D*(i-1+1) := congrArg (fun k => D*k) e.symm
        _ = D*(i-1)+D := by rw [Nat.mul_add,Nat.mul_one]
    · refine ⟨⟨i,j-1,false,.b⟩,hok,0,0,D,by omega,?_⟩
      change D*i+0=D*i+0 ∧ D*j+0=D*(j-1)+D
      have e : j-1+1=j := by omega
      refine ⟨rfl,?_⟩
      calc
        D*j+0 = D*j := Nat.add_zero _
        _ = D*(j-1+1) := congrArg (fun k => D*k) e.symm
        _ = D*(j-1)+D := by rw [Nat.mul_add,Nat.mul_one]

-- Optional supply of the two division witnesses. Every direct checker
-- above can instead take externally presented quotients and remainders.
theorem cover_every_scaled_point (n D X Y : Nat) (hn : 0<n) (hD : 0<D)
    (h : X+Y≤D*n) : ∃ o : Occ, valid n o ∧ covers D X Y o := by
  have ex := Nat.mod_add_div X D
  have ey := Nat.mod_add_div Y D
  have e : D*(X/D+Y/D)+X%D+Y%D=X+Y := by
    rw [Nat.mul_add]
    omega
  have hx : D*(X/D)+X%D=X := by omega
  have hy : D*(Y/D)+Y%D=Y := by omega
  have result := coverage_witness n D (X/D) (Y/D) (X%D) (Y%D) hn hD
    (Nat.mod_lt _ hD) (Nat.mod_lt _ hD) (e ▸ h)
  rw [hx,hy] at result
  exact result

#print axioms cover_every_scaled_point
#print axioms coverage_witness
#print axioms cell_coverage
#print axioms raw_pair
#print axioms boundary_complete
#print axioms boundary_sound
#print axioms square_roundtrip
#print axioms face_roundtrip
end DirectTriangleGrid

/-!
# Direct triangle grid, at any positive resolution

Use an integer point (i,j) for the barycentric grid point with weights
(n-i-j,i,j) at resolution n. The upright and downward faces are closed-form
inequality tests on i,j,n. No recursively produced mesh, predecessor mesh,
or dyadic restriction is used in this file. The arithmetic substrate is
Nat, not arithmetic from no premises.

Checked here:
* Direct coverage of every rational point given a positive coordinate
  scale, with explicit nonnegative barycentric weights in a face.
  coverage_witness takes local quotient/remainder data and uses no division.
  The optional cover_every_scaled_point adapter supplies it using Nat division.
* The interior-partner map is an involution, preserves valid occurrences,
  swaps endpoint roles, and changes the face tag. The three outside sides
  are exactly the indexed outside roster. Proofs use local cases, not
  induction over a grid or a subdivision history.
* Faces and the square of indices are explicitly bijective by reflection.
  Thus there are n by n faces in the ordinary finite interpretation.

Analytic use, hand only: place an arbitrary rational triangle by the affine
image of this grid. Its subfaces have the original three edge lengths
divided by n. If every subedge midpoint stays a fixed distance from the
pole, the exact reciprocal cubic identity bounds each little face by
the original product of side lengths divided by four times the cube of
the distance margin times the cube of n. Pairing opposite incidences
leaves only the boundary. There are n squared faces, giving an outer
error at most the same original side product divided by four times the
cube of the margin times n. This argument does not require a saved sequence
of grids; choose a fresh sufficiently large n for each requested tolerance.
A guard on the filled triangle supplies the required uniform midpoint
margin. A boundary-only guard does not supply it.

A general contour theorem still needs the actual complex finite-sum
assembly, compatible sample values, the definition and uniqueness of the
contour Cauchy name, and (for Cauchy's formula) the nonzero period around a
pole. None of those is asserted as a Lean theorem in this geometry file.
-/
