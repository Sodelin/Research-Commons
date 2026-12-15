import SquareListGuard1955
set_option autoImplicit false
namespace CoefficientPole.SquareListMargin
open ModulusZone (Value)
open RationalProgram (Form eval Away)
open WindowSlope (le)
open SquareListGuard (denom)
open MovingWindow (atom)

theorem direct {c : Value} {k : Int} (K : 0 ≤ k) (H : c.d ≤ k*c.v)
    (x : Value) (fs : List Form) : Away k (eval (denom c fs) x) := by
  let y := eval (denom c fs) x
  have L : c.v * y.d ≤ y.v * c.d := SquareListGuard.lower x c fs
  have T := Int.mul_le_mul_of_nonneg_left L K
  have U := Int.mul_le_mul_of_nonneg_right H (Int.le_of_lt y.pos)
  have V : c.d * y.d ≤ (k * y.v) * c.d := by
    exact Int.le_trans U (by simpa only [Int.mul_assoc] using T)
  left
  exact Int.le_of_mul_le_mul_right (by simpa only [Int.mul_comm c.d y.d] using V) c.pos

def check (c : Value) (k : Int) : Bool :=
  decide (0 ≤ k ∧ c.d ≤ k*c.v)

theorem sound {c : Value} {k : Int} (H : check c k = true)
    (x : Value) (fs : List Form) : Away k (eval (denom c fs) x) :=
  let P := of_decide_eq_true (p:=0 ≤ k ∧ c.d ≤ k*c.v) H
  direct P.1 P.2 x fs

theorem sharpEmpty {c : Value} {k : Int} (C : 0<c.v) (K : 0 ≤ k)
    (x : Value) : Away k (eval (denom c []) x) ↔ check c k = true := by
  constructor
  · intro H
    change c.d ≤ k*c.v ∨ c.d ≤ k*(-c.v) at H
    rcases H with h|h
    · exact decide_eq_true ⟨K,h⟩
    · have Z := Int.mul_nonpos_of_nonneg_of_nonpos K (by omega : -c.v ≤ 0)
      have P := c.pos
      omega
  · intro H
    exact sound H x []

def big : Value := ⟨100,3,by decide⟩
#eval check big 1
#eval check big 0
#print axioms direct
#print axioms sound
#print axioms sharpEmpty
end CoefficientPole.SquareListMargin
