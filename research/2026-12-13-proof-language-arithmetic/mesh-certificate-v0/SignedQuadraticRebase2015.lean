import BernsteinRawQuadratic2010
import NearMissSquare2010
set_option autoImplicit false
namespace CoefficientPole.SignedQuadraticRebase
open BernsteinMidpoint2005 (Controls p left right check splitCheck)
open BernsteinRawQuadratic (controls exactCoordinates)

/-- Rebase x=−2+5s: the signed input interval [−2,3] becomes [0,1].
The polynomial is (x−1/2)^2+2^-20, with a common denominator of 2^20. -/
def c : Controls := controls 6553601 (-26214400) 26214400

theorem vector : c=(13107202,-13107198,13107202) := rfl
theorem children : left c=(52428808,8,8) ∧ right c=(8,8,52428808) := ⟨rfl,rfl⟩
theorem rejects_unsplit : check 2 c=false := rfl
theorem accepts_split : splitCheck 8 c=true := rfl

theorem exact_signed_rebase (d v : Int) :
    p c (d-v) v = 2*(6553600*(2*v-d)*(2*v-d)+d*d) := by
  unfold c
  rw [exactCoordinates]
  have D :
      6553601*d*d+(-26214400)*v*d+26214400*v*v =
      25*(262145*d*d-1048576*v*d+1048576*v*v)-24*(d*d) := by
    simp only [Int.mul_add,Int.mul_sub,Int.mul_assoc]
    omega
  rw [D, NearMissSquare.homogeneous]
  simp only [Int.mul_add,Int.mul_assoc]
  omega

def zeroC : Controls := controls 6553600 (-26214400) 26214400
theorem zeroBoundary : splitCheck 0 zeroC=true ∧ splitCheck 8 zeroC=false := ⟨rfl,rfl⟩
theorem zeroAtMidpoint : p zeroC 1 1 = 0 := rfl

def negativeC : Controls := controls 6553599 (-26214400) 26214400
theorem negativeBoundary : splitCheck 0 negativeC=false ∧ p negativeC 1 1 = -8 := ⟨rfl,rfl⟩

#print axioms vector
#print axioms exact_signed_rebase
#print axioms zeroBoundary
#print axioms negativeBoundary
end CoefficientPole.SignedQuadraticRebase
