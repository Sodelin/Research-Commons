import GaugeRotations
set_option autoImplicit false
namespace GaugeCollision
open ModulusZone (Value)
open GaugeReplay (Tree Valid check accept run matchSpine)
open RelationalTail (Family Late Sep)
open ReverseLocal (atPoint)
open WindowSlope (area)
open EndpointMotion (add)
open MovingWindow (atom)
open SignedOrderCore PairArithmetic

def P (_ : Value) := NamedGraph.constant (atom 0)
def exactCell (n : Int) := Tree.cell (atom n) (atom n) (atom n)
def good := Tree.fork (atom 1) (exactCell 0) (exactCell 0)
def bad := Tree.fork (atom 1) (exactCell 1) (exactCell (-1))

private theorem fixed (x : Value) (n : Nat) : Late (atPoint P x) n (atom 0) :=
  ⟨n,Nat.le_refl _,x,rfl,rfl⟩

private theorem zero {u v : Value} {n : Nat} (h : Late (atPoint P u) n v) :
    v=atom 0 := by
  obtain ⟨_,_,_,_,e⟩ := h
  exact e

theorem genuine : Valid P good (atom 0) (atom 2) := by
  refine ⟨fun n => ⟨_,fixed _ n⟩,?_,?_⟩
  all_goals
    intro k hk
    refine ⟨0,?_⟩
    intro x y hx hy
    rw [zero hx,zero hy]
    constructor <;> intro e <;> exact noLt (refl _) (RelationalTail.pos hk e)

theorem forged : ¬Valid P bad (atom 0) (atom 2) := by
  intro h
  obtain ⟨_,c,_⟩ := h
  obtain ⟨n,g⟩ := c 1 (positive 0)
  exact (g _ _ (fixed _ n) (fixed _ n)).1 (show Sep 1 (atom 0)
    (add (area (atom 0) (atom 1) (atom 1)) (atom 0)) from refl _)

-- Even literal equality of both aggregate boundaries and the score, plus
-- successful strict arithmetic replay, cannot certify the leaf obligations.
theorem collision :
    run good (atom 0) (atom 2) = run bad (atom 0) (atom 2) ∧
    accept 100 (atom (-1)) (atom 1) (run bad (atom 0) (atom 2)) = true ∧
    matchSpine good bad = false ∧
    Valid P good (atom 0) (atom 2) ∧ ¬Valid P bad (atom 0) (atom 2) :=
  ⟨rfl,rfl,rfl,genuine,forged⟩

#print axioms genuine
#print axioms forged
#print axioms collision
end GaugeCollision
