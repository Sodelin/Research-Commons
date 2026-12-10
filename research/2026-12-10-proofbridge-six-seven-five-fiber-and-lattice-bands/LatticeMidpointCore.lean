import Std
namespace ProofBridge1400

/- Arithmetic and one finite literal witness for the lattice midpoint bound.
Cycle connectivity and the strict saturation obstruction are hand arguments. -/
theorem bipartite_cut_budget (m c H W N length : Int)
    (hspan : 2*(W-1) ≤ length) (hvertices : N ≤ W)
    (hlength : length = 2*N-(2*m+2*c)+2*H) :
    m ≤ 1+H-c := by omega

theorem strict_two_extra_limit (m R k : Int) (hk : k=2)
    (hstrict : m ≤ (R-1)*k) : m ≤ 2*R-2 := by
  rw [hk] at hstrict
  simp only [Int.sub_mul, Int.one_mul, Int.mul_comm R 2] at hstrict
  omega

theorem strict_triple_no_cycle (m R k : Int) (hr : R=1)
    (hstrict : m ≤ (R-1)*k) : m ≤ 0 := by simp [hr] at hstrict; exact hstrict

def traversal : List (Int × Int × Int) :=
  [(0,-1,1),(-2,0,1),(-3,3,-1),(1,2,1),(2,0,3),(-1,2,1)]
def row (x : Int × Int × Int) := x.1
def col (x : Int × Int × Int) := x.1+x.2.1
def nextrow (x : Int × Int × Int) := x.1+x.2.1-x.2.2
def signedCount (t : Int) : Int :=
  ((traversal.map fun z => z.2.1).count t : Int) -
  ((traversal.map fun z => z.2.2).count t : Int)

theorem radius_two_literal_certificate :
    (traversal.map row).eraseDups.length=6 ∧
    (traversal.map col).eraseDups.length=6 ∧
    traversal.map nextrow = (traversal.map row).tail ++ [0] ∧
    ([-1,0,1,2,3].map signedCount) = [0,2,-4,2,0] := by decide

end ProofBridge1400
#print axioms ProofBridge1400.bipartite_cut_budget
#print axioms ProofBridge1400.strict_two_extra_limit
#print axioms ProofBridge1400.strict_triple_no_cycle
#print axioms ProofBridge1400.radius_two_literal_certificate

