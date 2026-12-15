import FastGuard1950
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
namespace CoefficientPole.FastPositiveQuadratic
open ModulusZone (Value)
open MovingWindow (atom)
open RationalProgram (Form Safe Away effort)
open FastGuard (Checked)
open WindowSlope (le)

private theorem margin (a b c : Value) (cs : List Value) (A : 0 ≤ a.v) (C : 0 < c.v)
    (H : ∀ d ∈ cs, 0 ≤ d.v) : ∀ x, PoleFixture.In a b x →
    Away c.d (FiniteHornerModulus.eval x (c::cs)) := by
  intro x X
  have hx : 0 ≤ x.v := by
    have i := Int.le_trans (Int.mul_nonneg A (Int.le_of_lt x.pos)) X.1
    exact Int.le_of_mul_le_mul_right (by simpa [Int.zero_mul,Int.mul_comm a.d x.v] using i) a.pos
  let z := RealLinear.mul x (FiniteHornerModulus.eval x cs)
  have P : 0 ≤ z.v := Int.mul_nonneg hx (PositiveHornerGuard.eval_nonneg hx cs H)
  have R : le c (EndpointMotion.add z c) := by
    dsimp only [le,EndpointMotion.add,AdjacentSplice.plus]
    rw [Int.add_mul]
    have P' : 0 ≤ (z.v*c.d)*c.d := Int.mul_nonneg (Int.mul_nonneg P (Int.le_of_lt c.pos)) (Int.le_of_lt c.pos)
    have A : c.v*(z.d*c.d) = (c.v*z.d)*c.d := by ac_rfl
    rw [A]
    omega
  exact FiniteGuardReadout.above C R

def emit (a b c : Value) (cs : List Value) (ab : le a b) (A : 0 ≤ a.v) (C : 0 < c.v)
    (H : ∀ d ∈ cs, 0 ≤ d.v) :
    Checked a b (.recip (2*c.d) (QuotientPacket.expression (c::cs))) := by
  let f := Form.recip c.d (QuotientPacket.expression (c::cs))
  have G : Safe a b f := ⟨QuotientPacket.safe _,c.pos,fun x X=>by
    rw [QuotientPacket.expression_eval]
    exact margin a b c cs A C H x X⟩
  let t := (ComputablePositiveGuard.compileAt (ExecutableStepMesh.build (effort a b f) a b ab) G (Int.le_refl _))
  have T := t.checks
  change RationalProgram.verify a b t.mesh (RationalProgram.widen (.recip c.d (QuotientPacket.expression (c::cs))))=true at T
  rw [RationalProgram.widen,QuotientPacket.widen_expression] at T
  exact ⟨t.mesh,T⟩

def quadratic : Checked (atom 0) (atom 2)
    (.recip (2*(atom 1).d) (QuotientPacket.expression [atom 1,atom 0,atom 1])) :=
  emit (atom 0) (atom 2) (atom 1) [atom 0,atom 1] (by decide) (by decide) (by decide) (by
    intro d H
    simp at H
    rcases H with rfl|rfl <;> decide)

private def leaves : RationalProgram.Tree → Nat
  | .leaf => 1
  | .split _ a b => leaves a + leaves b

#eval leaves quadratic.mesh
#print axioms emit
#print axioms quadratic
end CoefficientPole.FastPositiveQuadratic
