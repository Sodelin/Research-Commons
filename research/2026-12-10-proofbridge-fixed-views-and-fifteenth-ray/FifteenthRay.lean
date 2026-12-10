import Std

namespace FifteenthRay

def countA (j : Int) := 5*j+3
def countB (j : Int) := 3*j+2
def countC (j : Int) := 6*j+3
def scale (j : Int) := 15*j+10

def rows (a b c : Int) := 5+7*a+16*b+4*c
def x (a b c : Int) := -5-3*a-7*b-4*c
def y (b : Int) := -5*b
def z (b c : Int) := 1+3*b+c

/-- Affine pump arithmetic on the whole zero-slack residue of the 107/15 ray. -/
theorem exact_tight_residue (j : Int) (h : 0 ≤ j) :
    0 ≤ countA j ∧ 0 ≤ countB j ∧ 0 ≤ countC j ∧
    x (countA j) (countB j) (countC j) = -4*scale j ∧
    y (countB j) = -scale j ∧
    z (countB j) (countC j) = scale j ∧
    15*rows (countA j) (countB j) (countC j) = 107*scale j-20 := by
  unfold countA countB countC scale rows x y z
  omega

theorem zero_slack_implies_residue (m n : Int) (h : 15*n = 107*m-20) :
    m % 15 = 10 := by omega

def rounded (m : Int) := (107*m-6)/15
def bottomSlack (m : Int) := 15*rounded m - (107*m-20)
def exactRows (m : Int) := rounded m + if m%15=2 then 1 else 0

theorem slack_one (m : Int) : bottomSlack m = 1 ↔ m%15=2 := by
  unfold bottomSlack rounded
  omega

theorem pump_advance (m : Int) : exactRows (m+15) = exactRows m + 107 := by
  have h₁ : rounded (m+15) = rounded m+107 := by unfold rounded; omega
  have h₂ : (m+15)%15 = m%15 := by omega
  simp only [exactRows,h₁,h₂]
  omega

#print axioms slack_one
#print axioms pump_advance
#print axioms exact_tight_residue
#print axioms zero_slack_implies_residue
end FifteenthRay
