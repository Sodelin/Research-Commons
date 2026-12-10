import Lean
namespace ProofBridge.BBBD
abbrev P := Int × Int
def O : P := (0,0)
def A : P := (-1,0)
def B : P := (0,-1)
def C : P := (1,-1)
def s : P := (-1,-1)
def det (a b : P) : Int := a.1*b.2-a.2*b.1
def minus (a b : P) : P := (a.1-b.1,a.2-b.2)
def col (a b c : P) : Int := det (minus b a) (minus c a)

theorem pair_case : col O A s ≠ 0 ∧ col O B s ≠ 0 ∧ col O C s ≠ 0 ∧
    col A B s ≠ 0 ∧ col A C s ≠ 0 ∧ col B C s = 0 := by decide

def mix (x y z : Int) (a b c : P) : P :=
  (x*a.1+y*b.1+z*c.1,x*a.2+y*b.2+z*c.2)

theorem triple_cases :
    col O B C ≠ 0 ∧ 0+2-1 = (1:Int) ∧ mix 0 2 (-1) O B C = s ∧
    col A B C ≠ 0 ∧ mix 0 2 (-1) A B C = s ∧
    col O A C ≠ 0 ∧ -2+2+1 = (1:Int) ∧ mix (-2) 2 1 O A C = s ∧
    col O A B ≠ 0 ∧ -1+1+1 = (1:Int) ∧ mix (-1) 1 1 O A B = s := by decide
#print axioms pair_case
#print axioms triple_cases
end ProofBridge.BBBD
