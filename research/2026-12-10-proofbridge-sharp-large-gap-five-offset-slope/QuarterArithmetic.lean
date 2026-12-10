import Lean
namespace QuarterArithmetic

/-- W₂ is twice the hand proof's slack W. No combinatorial slot estimate is
    supplied here: the two accounting bounds and Euler identity are premises. -/
theorem trace (x z g ell e sa W₂ C m : Int)
    (budget : C ≤ 4*x + 2*sa + 4*(z+g) + 4*ell - W₂)
    (saved : 2*sa + e - z ≤ W₂)
    (euler : C = m - 1 + z + g + 2*ell) :
    m-1 ≤ 4*x + 4*z + 3*g + 2*ell - e := by omega

theorem roundedLower (m k : Nat) (hm : 1 ≤ m) (hk : m ≤ k+1)
    (h : m-1 ≤ 4*(k+1-m)) :
    m-1 + (m+2)/4 ≤ k := by omega

theorem longBlockFraction (n : Nat) : 4*(5*n+6) = 5*(4*n+4)+4 := by omega

/-- The winding-nine boundary regime is an exact consequence of the trace,
    not a proof of the exclusion of that regime. -/
theorem nineEquality (x z g ell e : Nat)
    (h₁ : x+z+g+2*ell = 2)
    (h₂ : (8:Int) ≤ 4*(x:Int)+4*(z:Int)+3*(g:Int)+2*(ell:Int)-(e:Int)) :
    g=0 ∧ ell=0 ∧ e=0 := by omega

#print axioms trace
#print axioms roundedLower
#print axioms longBlockFraction
#print axioms nineEquality
end QuarterArithmetic
