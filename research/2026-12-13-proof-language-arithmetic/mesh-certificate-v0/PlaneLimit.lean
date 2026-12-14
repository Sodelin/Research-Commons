import PlanePolygon
set_option autoImplicit false
namespace PlaneTaylor
open SignedOrderCore PairArithmetic
open ModulusZone (Value)
open PlanarFTC (Vector Box)
open PolygonMesh (Path)
open PolygonChord (Read)
open StepMesh (Grid)
open SegmentMesh (coord)
open SegmentFTC (diffV)
open MovingWindow (Near)
open MixedMesh (stage)
variable {a b : Value} {z w : Vector} {s k : Int} {P : Path a b z w}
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






theorem limit (d : Valid s P) (hk : 0<k) :
    ∃ m : Int, 0<m ∧ ∀ j, m≤j → ∀ g : Grid j a b,
      (∃ u, Read s P g u) ∧ ∀ u, Read s P g u → Box k u (diffV (H s w) (H s z)) := by
  have sm := (compile d true).2.2.1
  have hp := mulPos (positive 1) hk
  obtain ⟨m,hm,f⟩ := PolygonChord.convergence P sm s hp
  obtain ⟨n,nm⟩ := cofinal m
  refine ⟨m,hm,?_⟩
  intro j mj g
  refine ⟨PolygonChord.allGrids (PolygonMesh.continuous P sm s true) (tri hm mj) g,?_⟩
  intro u r
  have pt (i : Bool) : Near k (coord i u) (PrimitiveChord.gapV (prim s i) z w) := by
    obtain ⟨_,⟨l,nl,h,v,q,rfl⟩,e⟩ := PrimitiveChord.approximate (compile d i).2.2.2 hp n
    have p := f j (stage l) mj (tri nm (stageLe nl)) g h u v r q
    have t : Near (2*k) (coord i u) (coord i v) := by
      cases i
      · exact p.2
      exact p.1
    exact ⟨fun bad => (RelationalTail.split bad (coord i v)).elim t.1 e.1,
      fun bad => (RelationalTail.split bad (coord i v)).elim e.2 t.2⟩
  exact ⟨pt true,pt false⟩
#print axioms limit
end PlaneTaylor
