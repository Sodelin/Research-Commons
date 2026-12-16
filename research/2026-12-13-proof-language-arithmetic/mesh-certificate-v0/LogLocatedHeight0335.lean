import LogHeightBracket0335
import SpikePost
import TubeLock
set_option autoImplicit false
namespace CoefficientPole.LogLocatedHeight0335
open ModulusZone (Value)
open RelationalTail (Lower Upper mid)
open MovingWindow (atom)
open RationalProgram (inv)
open EndpointMotion (add)
open OrientedCut (neg)
open CutAudit (lt)
open WindowSlope (area)
open SignedOrderCore (weak)
open AdjacentSplice (Same)
open LogPositivity0335 (interval)

private theorem zeroLeft (v : Value) : Same (add (atom 0) v) v := by
  simp [Same,add,AdjacentSplice.plus,atom]

private theorem undo (h s : Value) : Same (add s (add h (neg s))) h := by
  simp only [Same,add,AdjacentSplice.plus,neg,Int.mul_add,Int.add_mul,Int.mul_neg,Int.neg_mul,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

/-- Locating a target height needs only the positive lower increment
    bound. It does not require deciding whether log(x) equals the height. -/
theorem locate {x y h : Value} (X : lt (atom 1) x) (Y : lt x y) :
    Upper (interval (atom 1) x) h ∨ Lower (interval (atom 1) y) h := by
  have A : 0<(atom 1).v := by decide
  have XP := ReciprocalOrder0330.pointPositive A (weak X)
  have YP := ReciprocalOrder0330.pointPositive XP (weak Y)
  let B := area x y (inv y)
  have BP : lt (atom 0) B := by
    simp only [lt,atom,Int.zero_mul,Int.mul_one]
    unfold B
    rw [TernarySecantControl0215.areaEq,ReciprocalOrder0330.invPos YP]
    exact Int.mul_pos (RationalMeshMean0235.positiveGap Y) y.pos
  let q := mid (atom 0) B
  have Q := TubePatch.middle BP
  have L := LogHeightBracket0335.lower XP Q.2
  let s := mid (atom 0) q
  have S := TubePatch.middle Q.1
  let t := add h (neg s)
  have TH : lt t h := GaugeReplay.carryLt (zeroLeft t) (undo h s) (Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.strict_add S.1 t)
  have HQ : lt h (add t q) := by
    rw [FamilyFTC.sym t q]
    exact GaugeReplay.carryLt (undo h s) rfl (Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.strict_add S.2 t)
  obtain ⟨LS,LC⟩ := ReciprocalIntegrable0335.ready A X
  rcases (MetricChart.core LS LC).locate t h TH with LT|UH
  · exact .inr ((((LogPositivity0335.cocycle A X Y).2 h).1).mpr ⟨t,q,LT,L,HQ⟩)
  · exact .inl UH

#print axioms locate
end CoefficientPole.LogLocatedHeight0335

