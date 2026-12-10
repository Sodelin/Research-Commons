import Lean
namespace A7ResidueArithmetic
/-- The three return loops preserve reduced slack in the concrete, separate checker. -/
theorem loopResidue (x y z : Int) :
    (14*x+y+z)-3*(-6*x-y+z)-2*(-4*x+2*y-z) = 40*x := by omega

theorem repair (a d t m x y z : Int)
    (hx : m-d+3*a+2*t = 40*x)
    (hy : y = 10*x-a-t) (hz : z = 16*x-2*a-t) :
    a-6*x-y+z = 0 ∧ d+14*x+y+z = m ∧ t-4*x+2*y-z = 0 := by omega

theorem pump : (44+22*10+7*16 : Int) = 376 ∧ 5*376 = 47*40 := by decide

theorem driftCounts (m n s : Int) (h : 5*n=47*m-7+s) :
    5*(n+376)=47*(m+40)-7+s := by omega

#print axioms loopResidue
#print axioms repair
#print axioms driftCounts
end A7ResidueArithmetic
