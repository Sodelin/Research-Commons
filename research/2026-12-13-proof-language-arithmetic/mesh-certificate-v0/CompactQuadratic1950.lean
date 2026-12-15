import FastPositiveQuadratic1950
set_option autoImplicit false
namespace CoefficientPole.CompactQuadratic
open ModulusZone (Value)
open MovingWindow (atom)
open RationalProgram (Form eval Safe)
open FastGuard (Checked)
def denom : Form := .sum (.prod .input .input) (.const (atom 1))
theorem safe : Safe (atom 0) (atom 2) (.recip 1 denom) := by
  refine ⟨⟨⟨True.intro,True.intro⟩,True.intro⟩,by decide,fun x _=>.inl ?_⟩
  change x.d*x.d*1 ≤ 1*((x.v*x.v)*1+1*(x.d*x.d))
  simp only [Int.mul_one,Int.one_mul]
  have H : 0 ≤ x.v*x.v := by
    rcases Int.lt_trichotomy x.v 0 with I|I|I
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg I I)
    · simp [I]
    · exact Int.le_of_lt (Int.mul_pos I I)
  omega
def actual : Checked (atom 0) (atom 2) (.recip 2 denom) :=
  let n := RationalProgram.effort (atom 0) (atom 2) (.recip 1 denom)
  let t := ComputablePositiveGuard.compileAt (ExecutableStepMesh.build n (atom 0) (atom 2) (by decide)) safe (Int.le_refl _)
  ⟨t.mesh,t.checks⟩
private def leaves : RationalProgram.Tree → Nat
  | .leaf => 1
  | .split _ a b => leaves a + leaves b
#eval leaves actual.mesh
#eval RationalProgram.verify (atom 0) (atom 2) actual.mesh (.recip 2 denom)
#print axioms actual
end CoefficientPole.CompactQuadratic
