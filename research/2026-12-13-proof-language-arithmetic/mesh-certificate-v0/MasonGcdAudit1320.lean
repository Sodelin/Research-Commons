import MasonActualStockGcd1315
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0
namespace CoefficientPole.MasonGcdAudit1320
open IntegerPseudoEuclid (combine)
open ListDegree (lastDegree diffList)
open IntegerRowArithmetic (plus)
open MasonCertificateCheck (sameRows)

def commonDegree (p : List Int) : Option Nat := lastDegree (combine p (diffList p)).row

def remainderDegree (p : List Int) : Option Nat :=
  match lastDegree p, commonDegree p with
  | some i, some j => if j≤i then some (i-j) else none
  | _,_ => none

namespace Nonlinear
def a : List Int := [1,0,-2,0,1]
def b : List Int := [0,0,4]
def c : List Int := [1,0,2,0,1]

theorem computed :
    sameRows (plus a b) c=true ∧ lastDegree (combine a b).row=some 0 ∧
    commonDegree a=some 2 ∧ commonDegree b=some 1 ∧ commonDegree c=some 2 ∧
    remainderDegree a=some 2 ∧ remainderDegree b=some 1 ∧ remainderDegree c=some 2 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem trailing_aliases :
    commonDegree (a++[0,0])=commonDegree a ∧
    remainderDegree (b++[0,0,0])=remainderDegree b ∧
    lastDegree (combine (a++[0]) (b++[0,0])).row=some 0 := by
  exact ⟨by decide,by decide,by decide⟩

/-- Changing only the constant coefficient preserves C's degree, but the
    input is no longer a sum triple. The raw sum check must be independent. -/
theorem malformed :
    lastDegree [2,0,2,0,1]=lastDegree c ∧
    lastDegree (combine a b).row=some 0 ∧ sameRows (plus a b) [2,0,2,0,1]=false := by
  exact ⟨by decide,by decide,by decide⟩
end Nonlinear

namespace Shared
def a : List Int := [1,-4,6,-4,1]
def b : List Int := [2,-8,12,-8,2]
def c : List Int := [3,-12,18,-12,3]

/-- (X−1)^4 + 2(X−1)^4 = 3(X−1)^4.
    All three squarefree degrees are 1; dropping the source unit guard
    would therefore claim the false strict bound 4<1+1+1. -/
theorem guard_needed :
    sameRows (plus a b) c=true ∧ lastDegree c=some 4 ∧
    lastDegree (combine a b).row=some 4 ∧
    commonDegree a=some 3 ∧ commonDegree b=some 3 ∧ commonDegree c=some 3 ∧
    remainderDegree a=some 1 ∧ remainderDegree b=some 1 ∧ remainderDegree c=some 1 ∧
    ¬(4<(1+1+1 : Nat)) := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
end Shared

theorem empty_constant :
    remainderDegree []=none ∧ remainderDegree [0,0,0]=none ∧
    remainderDegree [-7,0,0]=some 0 ∧ remainderDegree [0,0,0,1]=some 1 := by
  exact ⟨by decide,by decide,by decide,by decide⟩

#print axioms Nonlinear.computed
#print axioms Nonlinear.trailing_aliases
#print axioms Nonlinear.malformed
#print axioms Shared.guard_needed
#print axioms empty_constant
end CoefficientPole.MasonGcdAudit1320
