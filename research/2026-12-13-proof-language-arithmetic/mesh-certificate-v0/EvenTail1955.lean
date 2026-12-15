import FastPositiveQuadratic1950
set_option autoImplicit false
namespace CoefficientPole.EvenTail
open ModulusZone (Value)
open MovingWindow (atom)
open RealLinear (mul)
open EndpointMotion (add)
open RationalProgram (Form Safe Away effort)
open FastGuard (Checked)
open WindowSlope (le)
open FiniteHornerModulus (eval)

def tail : List Value → List Value
  | [] => []
  | c::cs => atom 0 :: c :: tail cs

theorem nonnegative (x : Value) (cs : List Value) (H : ∀ d ∈ cs, 0 ≤ d.v) :
    0 ≤ (RealLinear.mul x (eval x (tail cs))).v := by
  induction cs with
  | nil => simp [RealLinear.mul,eval,tail,atom]
  | cons c cs ih =>
    let y := EndpointMotion.add (RealLinear.mul x (eval x (tail cs))) c
    have Y : 0 ≤ y.v := Int.add_nonneg
      (Int.mul_nonneg (ih (fun d h => H d (.tail c h))) (Int.le_of_lt c.pos))
      (Int.mul_nonneg (H c (.head _)) (Int.le_of_lt (RealLinear.mul x (eval x (tail cs))).pos))
    have P : 0 ≤ x.v*x.v := by
      rcases Int.lt_trichotomy x.v 0 with I|I|I
      · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg I I)
      · simp [I]
      · exact Int.le_of_lt (Int.mul_pos I I)
    change 0 ≤ x.v * (x.v * y.v * 1 + 0 * (x.d * y.d))
    simp only [Int.mul_one,Int.zero_mul,Int.add_zero,←Int.mul_assoc]
    exact Int.mul_nonneg P Y

theorem margin (x c : Value) (cs : List Value) (C : 0 < c.v)
    (H : ∀ d ∈ cs, 0 ≤ d.v) : Away c.d (eval x (c :: tail cs)) := by
  let z := RealLinear.mul x (eval x (tail cs))
  have P : 0 ≤ z.v := nonnegative x cs H
  have R : le c (EndpointMotion.add z c) := by
    dsimp only [le,EndpointMotion.add,AdjacentSplice.plus]
    rw [Int.add_mul]
    have P' : 0 ≤ (z.v*c.d)*c.d := Int.mul_nonneg (Int.mul_nonneg P (Int.le_of_lt c.pos)) (Int.le_of_lt c.pos)
    have A : c.v*(z.d*c.d) = (c.v*z.d)*c.d := by ac_rfl
    rw [A]
    omega
  exact FiniteGuardReadout.above C R

def emit (a b c : Value) (cs : List Value) (ab : le a b) (C : 0 < c.v)
    (H : ∀ d ∈ cs, 0 ≤ d.v) :
    Checked a b (.recip (2*c.d) (QuotientPacket.expression (c::tail cs))) := by
  let f := Form.recip c.d (QuotientPacket.expression (c::tail cs))
  have G : Safe a b f := ⟨QuotientPacket.safe _,c.pos,fun x _=>by
    rw [QuotientPacket.expression_eval]
    exact margin x c cs C H⟩
  let t := ComputablePositiveGuard.compileAt (ExecutableStepMesh.build (effort a b f) a b ab) G (Int.le_refl _)
  have T := t.checks
  change RationalProgram.verify a b t.mesh (RationalProgram.widen (.recip c.d (QuotientPacket.expression (c::tail cs))))=true at T
  rw [RationalProgram.widen,QuotientPacket.widen_expression] at T
  exact ⟨t.mesh,T⟩

theorem ordinary (a b c : Value) (ps cs : List Value) (ab : le a b) (C : 0 < c.v)
    (H : ∀ d ∈ cs, 0 ≤ d.v) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive ps (c::tail cs))
      (QuotientPacket.slope ps (c::tail cs)) a b :=
  QuotientPacket.checked _ _ ab (emit a b c cs ab C H).checks

example (ps : List Value) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive ps [atom 1,atom 0,atom 0,atom 0,atom 1])
      (QuotientPacket.slope ps [atom 1,atom 0,atom 0,atom 0,atom 1]) (atom (-2)) (atom 2) :=
  ordinary _ _ (atom 1) ps [atom 0,atom 1] (by decide) (by decide)
    (by intro d h; simp at h; rcases h with rfl|rfl <;> decide)

#print axioms nonnegative
#print axioms margin
#print axioms emit
#print axioms ordinary
end CoefficientPole.EvenTail
