import Std

namespace ForcedQuarticCore

def bracketNumerator (p q : Int) : Int :=
  (441*q*q-64*p*p)*(441*q*q-16*p*p)-1600*q^4

theorem rootAtLeft : 0 < bracketNumerator 5 2 := by decide
theorem rootAtRight : bracketNumerator 21 8 < 0 := by decide
theorem leftProduct : (441*2*2-64*5*5 : Int)*(441*2*2-16*5*5) = 13981*16 := by decide
theorem rightFactor : (441*8*8-64*21*21 : Int) = 0 := by decide

theorem quadrantOutward (u w : Int) (hu : 0 < u) (hw : u < w) :
    -24*w + 4*u < 0 ∧ -8*w - 12*u < 0 := by omega

theorem quarterTurnShapes (x y : Int) :
    3*(-y)+x = x-3*y ∧ -y-3*x = -(3*x+y) := by omega

def bval (x : Bool) : Int := if x then 1 else 0
def axial (x y : Bool) : Int := bval x + bval y - 1
def pointScore (x y k e : Bool) : Int := axial x y * (bval k - bval e)

theorem squareCornerTruthTable (x y k e : Bool) :
    (x = true ∧ y = true → k = true) →
    (x = false ∧ y = false → k = false) →
    0 ≤ pointScore x y k e ∧
      (axial x y ≠ 0 ∧ pointScore x y k e = 0 → k = e) := by
  cases x <;> cases y <;> cases k <;> cases e <;> decide

#print axioms rootAtLeft
#print axioms squareCornerTruthTable
end ForcedQuarticCore
