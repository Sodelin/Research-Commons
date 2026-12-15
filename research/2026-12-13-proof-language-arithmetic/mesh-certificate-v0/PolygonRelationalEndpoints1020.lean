import PolygonCofinalComparison1015
import NamedContinuity
set_option autoImplicit false
namespace PolygonRelationalEndpoints1020
open ModulusZone (Value)
open PlanarFTC (Vector Box)
open PolygonMesh (Path)
open PolygonChord (Read sums)
open StepMesh (Grid)
open SegmentMesh (coord)
open RelationalTail (Late)
open NamedGraph (Agree constant)
open SignedOrderCore PairArithmetic
open MixedMesh (stage)
open MovingWindow (Near)
open PlanarAlgebra (EqV)
open PolygonReceiptComparison1010 (Controls Coherent)
open PolygonCofinalComparison1015 (Cofinal Separated)
variable {a b c d : Value} {z w x y E F : Vector} {s t : Int}
variable {P : Path a b z w} {Q : Path c d x y}

/-- A vector is a readout when both strict relations agree with its
    coordinates. No primitive function on the plane appears in this receipt. -/
def Exact (s : Int) (P : Path a b z w) (E : Vector) :=
  ∀ i : Bool, Agree (sums s i P) (constant (coord i E))

def Available (s : Int) (P : Path a b z w) :=
  ∃ m : Int, 0<m ∧ ∀ j, m≤j → ∀ g : Grid j a b, ∃ u, Read s P g u

private theorem stage_le {i j : Nat} (h : i≤j) : stage i≤stage j := by
  have r : Int.ofNat i+Int.ofNat (j-i)=Int.ofNat j := congrArg Int.ofNat (cut h)
  have g : Int.ofNat i ≤ Int.ofNat j := by
    change Int.NonNeg (Int.ofNat j-Int.ofNat i)
    rw [←r,comm,Int.sub_eq_add_neg,asc,PairArithmetic.inverse,Int.add_zero]
    exact Int.NonNeg.mk _
  exact orderJoin g (refl _)

private theorem weak_nat {i j : Nat} (h : stage i≤stage j) : i≤j := by
  apply Nat.le_of_not_lt
  intro e
  have q : stage (j+1)≤stage i := stage_le (Nat.succ_le_of_lt e)
  exact noLt (tri q h) (show stage j<stage (j+1) from refl _)

private theorem coordinate {u v : Vector} {k : Int} (i : Bool) (h : Box k u v) :
    Near k (coord i u) (coord i v) := by
  cases i
  · exact h.2
  · exact h.1

theorem control_of_exact (h : Exact s P E) (supply : Available s P) : Controls s P E := by
  intro k hk
  obtain ⟨i,l⟩ := NamedContinuity.close_of_agree (h true) hk
  obtain ⟨r,f⟩ := NamedContinuity.close_of_agree (h false) hk
  obtain ⟨m,hm,su⟩ := supply
  let R := if m≤stage (i+r) then stage (i+r) else m
  have aux : m≤R ∧ stage (i+r)≤R := by
    unfold R
    by_cases e : m≤stage (i+r)
    · rw [if_pos e]
      exact ⟨e,refl _⟩
    rw [if_neg e]
    exact ⟨refl _,order (fun b=>e (weak b))⟩
  have hR : 0<R := by
    unfold R
    split
    · exact positive _
    · exact hm
  refine ⟨R,hR,?_⟩
  intro j jR g
  refine ⟨su j (tri aux.1 jR) g,?_⟩
  intro u e
  obtain ⟨n,hn⟩ := oneRep (show 0<j from tri hR jR)
  change j=stage n at hn
  cases hn
  have m' : i+r≤n := weak_nat (tri aux.2 jR)
  have l' : i≤n := Nat.le_trans (Nat.le_add_right _ _) m'
  have f' : r≤n := Nat.le_trans (Nat.le_add_left _ _) m'
  exact ⟨l _ _ ⟨n,l',g,u,e,rfl⟩ ⟨i,Nat.le_refl _,rfl⟩,
    f _ _ ⟨n,f',g,u,e,rfl⟩ ⟨r,Nat.le_refl _,rfl⟩⟩

theorem exact_of_control (h : Controls s P E) : Exact s P E := by
  intro i
  constructor <;> intro k hk <;> obtain ⟨m,hm,g⟩ := h k hk <;> obtain ⟨n,e⟩ := oneRep hm <;>
    change m=stage n at e
  · refine ⟨n,?_⟩
    rintro _ _ ⟨j,nj,p,u,ru,rfl⟩ ⟨_,_,rfl⟩
    exact (coordinate i ((g _ (e.symm ▸ stage_le nj) p).2 u ru)).2
  · refine ⟨n,?_⟩
    rintro _ _ ⟨_,_,rfl⟩ ⟨j,nj,p,u,ru,rfl⟩
    exact (coordinate i ((g _ (e.symm ▸ stage_le nj) p).2 u ru)).1

theorem equivalent : Controls s P E ↔ Available s P ∧ Exact s P E :=
  ⟨fun h=>⟨by obtain ⟨m,hm,g⟩ := h 1 (positive 0);
              exact ⟨m,hm,fun j hj p=>(g j hj p).1⟩,exact_of_control h⟩,
    fun h=>control_of_exact h.2 h.1⟩

theorem compare_without_potential (p : Available s P) (q : Available t Q)
    (e : Exact s P E) (f : Exact t Q F) :
    (Cofinal s t P Q ↔ EqV E F) ∧ (Separated s t P Q ↔ ¬EqV E F) := by
  let pc := control_of_exact e p
  let qc := control_of_exact f q
  exact ⟨(PolygonCofinalComparison1015.cofinal_iff pc qc).trans
    (PolygonReceiptComparison1010.iff_gap pc qc),
    PolygonCofinalComparison1015.separated_iff_distinct pc qc⟩

#print axioms equivalent
#print axioms compare_without_potential
end PolygonRelationalEndpoints1020
