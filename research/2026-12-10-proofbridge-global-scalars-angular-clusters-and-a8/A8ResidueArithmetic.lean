import Lean
namespace A8ResidueArithmetic

/-- The cyclic residue repair verified in the independent graph checker. -/
theorem repair (a d t m x y z : Int)
    (hx : m-d+3*a+2*t = 48*x)
    (hy : y = 12*x-a-t) (hz : z = 19*x-2*a-t) :
    a-7*x-y+z = 0 ∧ d+17*x+y+z = m ∧ t-5*x+2*y-z = 0 := by omega

theorem driftPrimitive (p cost : Int) (h : 48*cost = 499*p) :
    (48 : Int) ∣ p := by
  refine ⟨43*cost-447*p, ?_⟩
  omega

def missing (s : Nat) : Bool := [1,2,3,4,5,7,11,13].contains s
def shifted (m : Nat) : Bool := [6,8,11,16,18,21,26,36].contains m
def leastSlack (m : Nat) : Nat := ((67 - 499*(m : Int)) % 48).toNat

/-- Checks only the arithmetic translation of the supplied missing-slack list. -/
theorem residueTable : ∀ r : Fin 48, missing (leastSlack r.val) = shifted r.val := by decide

#print axioms repair
#print axioms driftPrimitive
#print axioms residueTable
end A8ResidueArithmetic
