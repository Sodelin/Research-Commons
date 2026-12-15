import PolygonRelationalEndpoints1020
set_option autoImplicit false
namespace PolygonSparseEndpoint1025
open ModulusZone (Value)
open PlanarFTC (Vector Box)
open PlanarAlgebra (EqV)
open PolygonMesh (Path)
open PolygonChord (Read)
open StepMesh (Grid)
open SignedOrderCore PairArithmetic
open PolygonReceiptComparison1010 (Controls Coherent)
open PolygonRelationalEndpoints1020 (Available Exact)
variable {a b : Value} {z w E F : Vector} {s k : Int}
variable {P : Path a b z w}

/-- An arbitrarily late witnessed readout near a claimed coordinate pair.
    No convergence, primitive, or evaluation selector is part of the claim. -/
def Approaches (s : Int) (P : Path a b z w) (E : Vector) :=
  ∀ k : Int, 0<k → ∀ m : Int, ∃ j, m≤j ∧
    ∃ g : Grid j a b, ∃ u, Read s P g u ∧ Box k u E

private theorem flip {u v : Vector} (h : Box k u v) : Box k v u :=
  ⟨⟨h.1.2,h.1.1⟩,⟨h.2.2,h.2.1⟩⟩

private theorem join {u v w : Vector} (a : Box (2*k) u v) (b : Box (2*k) v w) :
    Box k u w := ⟨TubeAtlas.near_join a.1 b.1,TubeAtlas.near_join a.2 b.2⟩

private theorem upper_pair (u v : Int) : ∃ m, u≤m ∧ v≤m := by
  by_cases e : u≤v
  · exact ⟨v,e,refl _⟩
  · exact ⟨u,refl _,order (fun h=>e (weak h))⟩

/-- Internal stability checks only independent readings of the same path.
    Supply is separate so no vacuous convergence can satisfy the receipt. -/
theorem from_sparse (a : Available s P) (c : Coherent s s P P)
    (t : Approaches s P E) : Controls s P E := by
  intro k hk
  have h2 := mulPos (positive 1) hk
  obtain ⟨i,hi,p⟩ := c _ h2
  obtain ⟨m,hm,u⟩ := a
  obtain ⟨r,ir,mr⟩ := upper_pair i m
  obtain ⟨j,ij,g,v,hg,near⟩ := t _ h2 i
  have hr : 0<r := tri hi ir
  refine ⟨r,hr,?_⟩
  intro l rl h
  refine ⟨u l (tri mr rl) h,?_⟩
  intro v' hv
  exact join (p _ _ (tri ir rl) ij h g v' v hv hg) near

theorem to_sparse (p : Controls s P E) :
    Available s P ∧ Coherent s s P P ∧ Approaches s P E := by
  have supply := (PolygonRelationalEndpoints1020.equivalent.mp p).1
  have stable : Coherent s s P P :=
    (PolygonReceiptComparison1010.iff_gap p p).mpr ⟨rfl,rfl⟩
  refine ⟨supply,stable,?_⟩
  intro j hj r
  obtain ⟨i,hi,h⟩ := p j hj
  obtain ⟨k,rk,ik⟩ := upper_pair r i
  obtain ⟨g⟩ := StepMesh.supply (weak (PolygonMesh.ordered P)) k
  obtain ⟨u,ru⟩ := (h _ ik g).1
  exact ⟨k,rk,g,u,ru,(h _ ik g).2 u ru⟩

theorem sparse_iff :
    Controls s P E ↔ Available s P ∧ Coherent s s P P ∧ Approaches s P E :=
  ⟨to_sparse,fun h=>from_sparse h.1 h.2.1 h.2.2⟩

theorem unique_sparse (a : Available s P) (c : Coherent s s P P)
    (e : Approaches s P E) (f : Approaches s P F) : EqV E F :=
  (PolygonReceiptComparison1010.iff_gap (from_sparse a c e) (from_sparse a c f)).mp c

/-- When the path is smooth in the checked polygon model, read availability
    and internal stability follow; only the sparse endpoint witness remains. -/
theorem exact_iff_sparse (sm : PolygonMesh.Smooth P) :
    Exact s P E ↔ Approaches s P E := by
  have a : Available s P :=
    ⟨1,positive 0,fun j hj g=>PolygonChord.allGrids
      (PolygonMesh.continuous P sm s true) (tri (positive 0) hj) g⟩
  have c : Coherent s s P P := fun _ hk=>PolygonChord.convergence P sm s hk
  exact ⟨fun h=>(to_sparse (PolygonRelationalEndpoints1020.control_of_exact h a)).2.2,
    fun h=>PolygonRelationalEndpoints1020.exact_of_control (from_sparse a c h)⟩

#print axioms sparse_iff
#print axioms unique_sparse
#print axioms exact_iff_sparse
end PolygonSparseEndpoint1025
