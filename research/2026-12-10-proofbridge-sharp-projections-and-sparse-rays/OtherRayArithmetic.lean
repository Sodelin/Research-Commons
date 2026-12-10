import Std
namespace SparseRays

def lower51 (m : Int) : Int := (51*m-3)/11
def slack51 (m : Int) : Int := 11*lower51 m - 51*m + 13
def rows51 (m : Int) : Int :=
  lower51 m + if m%11=5 ∨ m%11=8 ∨ m=3 then 1 else 0

theorem slack_zero_iff (m : Int) : slack51 m=0 ↔ m%11=5 := by
  unfold slack51 lower51
  omega

theorem slack_one_iff (m : Int) : slack51 m=1 ↔ m%11=8 := by
  unfold slack51 lower51
  omega

theorem pump51 (m : Int) (h : 4≤m) : rows51 (m+11)=rows51 m+51 := by
  have h₁ : lower51 (m+11)=lower51 m+51 := by unfold lower51; omega
  have h₂ : (m+11)%11=m%11 := by omega
  have h₃ : m≠3 := by omega
  have h₄ : m+11≠3 := by omega
  simp [rows51,h₁,h₂,h₃,h₄]
  omega

def lower133 (m : Int) : Int := (133*m-3)/12
def rows133 (m : Int) : Int := lower133 m + if m=1 ∨ m=2 then 1 else 0

theorem pump133 (m : Int) (h : 3≤m) : rows133 (m+12)=rows133 m+133 := by
  have h₁ : lower133 (m+12)=lower133 m+133 := by unfold lower133; omega
  have h₂ : m≠1 ∧ m≠2 ∧ m+12≠1 ∧ m+12≠2 := by omega
  simp [rows133,h₁,h₂]

#print axioms slack_zero_iff
#print axioms slack_one_iff
#print axioms pump51
#print axioms pump133
end SparseRays
