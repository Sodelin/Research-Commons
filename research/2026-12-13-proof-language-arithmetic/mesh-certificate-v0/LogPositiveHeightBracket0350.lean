import LogInverseBracket0350
import LogDyadicHeight0345
set_option autoImplicit false
namespace CoefficientPole.LogPositiveHeightBracket0350
open ModulusZone (Value)
open MovingWindow (atom)
open LogInverseBracket0350 (Bracket)

theorem heightPositive {h l r : Value} (B : Bracket h l r) : 0<h.v := by
  have R := ReciprocalIntegrable0335.ready (by decide : 0<(atom 1).v) B.start
  have L := LogPositivity0335.logPositive B.start
  have E := CutShape.separated R.1 L B.below
  change 0*h.d<h.v*1 at E
  simpa only [Int.zero_mul,Int.mul_one] using E

/-- Exactly positive rational heights admit a strict bracket above one. -/
theorem criterion (h : Value) : (∃ l r, Bracket h l r) ↔ 0<h.v := by
  constructor
  · rintro ⟨_,_,H⟩
    exact heightPositive H
  · intro H
    obtain ⟨A,B,C,D⟩ := LogDyadicHeight0345.arbitraryPositive h H
    exact ⟨_,_,A,B,C,D⟩

#print axioms heightPositive
#print axioms criterion
end CoefficientPole.LogPositiveHeightBracket0350
