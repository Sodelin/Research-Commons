import PlaneCircuit
import LightSegment
set_option autoImplicit false
namespace PlaneTaylor
open ModulusZone (Value)
open PlanarFTC (Vector)
open PlanarAlgebra (EqV)
open PolygonMesh (Path)
open SignedOrderCore (weak refl)
open MovingWindow (atom)
open RationalAnchor (At)
open SegmentFTC (along)
variable {a b : Value} {z w : Vector} {P : Path a b z w}

def splitPass : {a b : Value} → {z w : Vector} → Path a b z w → Bool
  | a,b,_,_,.edge _ _ p v => decide (LightGuard.Guard p v a b)
  | _,_,_,_,.join P Q _ => splitPass P && splitPass Q

private theorem both {a b : Bool} : (a && b)=true ↔ a=true ∧ b=true := by
  constructor
  · cases a <;> cases b <;> intro h
    · contradiction
    · contradiction
    · contradiction
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem split_iff (u : Uses 1 P) : splitPass P=true ↔ Valid 1 P := by
  induction P with
  | edge ab F p v =>
    constructor
    · intro h
      have d : LightGuard.Guard p v _ _ := of_decide_eq_true h
      exact ⟨u,LightGuard.clear d⟩
    intro h
    exact decide_eq_true ((LightGuard.complete (weak ab)).mpr h.2)
  | join P Q e l r =>
    constructor
    · intro h
      have k := both.mp h
      exact ⟨(l u.1).mp k.1,(r u.2).mp k.2⟩
    intro h
    exact both.mpr ⟨(l u.1).mpr h.1,(r u.2).mpr h.2⟩

theorem split_closed (u : Uses 1 P) (ok : splitPass P=true) (e : EqV z w) (i : Bool) :
    At (PolygonChord.sums 1 i P) (atom 0) :=
  closed ((split_iff u).mp ok) e i

-- This circuit fails at its corners: the split null diagonals cross them.
theorem null_corners : ¬ Valid 1 (circuit 1) :=
  fun h => (show splitPass (circuit 1)≠true by decide) ((split_iff (circuitUses 1)).mpr h)

-- Translate four units to the right to stay inside one component.
def shifted (s : Int) : Path (atom 0) (atom 4)
    (along (pt 4 (-1)) (pt 2 0) (atom 0))
    (along (pt 4 7) (pt 0 (-2)) (atom 4)) :=
  .join
    (.join
      (.edge (b:=atom 1) (refl _) (field s) (pt 4 (-1)) (pt 2 0))
      (.edge (b:=atom 2) (refl _) (field s) (pt 6 (-3)) (pt 0 2))
      (by unfold EqV AdjacentSplice.Same; decide))
    (.join
      (.edge (b:=atom 3) (refl _) (field s) (pt 10 1) (pt (-2) 0))
      (.edge (refl _) (field s) (pt 4 7) (pt 0 (-2)))
      (by unfold EqV AdjacentSplice.Same; decide))
    (by unfold EqV AdjacentSplice.Same; decide)


theorem shifted_zero (i : Bool) :
    At (PolygonChord.sums 1 i (shifted 1)) (atom 0) :=
  split_closed (P:=shifted 1) ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩ (by decide)
    (by unfold EqV AdjacentSplice.Same; decide) i

#print axioms split_iff
#print axioms split_closed
#print axioms null_corners
#print axioms shifted_zero
end PlaneTaylor
