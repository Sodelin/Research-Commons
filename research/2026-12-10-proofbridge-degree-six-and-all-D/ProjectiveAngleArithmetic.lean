import Lean

namespace ProofBridge.ProjectiveAngle

abbrev V := Int × Int
def det (a b : V) : Int := a.1*b.2-a.2*b.1
def num (a b c d : V) : Int := det a c * det b d
def den (a b c d : V) : Int := det b c * det a d

def choose {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _+1, [] => []
  | n+1, x::xs => ((choose n xs).map (x::·)) ++ choose (n+1) xs

def axes : List V := [(1,-1),(1,0),(2,1),(1,1),(1,2),(0,1)]
def axisQuartet : List V → Bool
  | [a,b,c,d] =>
    let n := num a b c d
    let e := den a b c d
    decide (e ≠ 0 ∧ (n = 2*e ∨ n = 3*e ∨ n = 4*e ∨ 2*n = 3*e ∨ 3*n = 4*e))
  | _ => false

theorem axis_table : (choose 4 axes).all axisQuartet = true := by decide

theorem all_large_values_present :
    num (1,-1) (1,0) (2,1) (0,1) = 3 * den (1,-1) (1,0) (2,1) (0,1) ∧
    num (1,-1) (1,0) (1,1) (0,1) = 2 * den (1,-1) (1,0) (1,1) (0,1) ∧
    num (1,-1) (2,1) (1,1) (0,1) = 4 * den (1,-1) (2,1) (1,1) (0,1) := by decide

theorem conjugate_outside_interval (n d : Int) (h : 0 < d) (s : 3*d < n) :
    0 < n-d ∧ 2*n < 3*(n-d) := by omega

#print axioms axis_table
#print axioms all_large_values_present
#print axioms conjugate_outside_interval

end ProofBridge.ProjectiveAngle
