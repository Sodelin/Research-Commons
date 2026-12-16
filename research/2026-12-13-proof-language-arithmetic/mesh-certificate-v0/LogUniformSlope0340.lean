import LogLocatedHeight0335
set_option autoImplicit false
namespace CoefficientPole.LogUniformSlope0340
open ModulusZone (Value)
open RelationalTail (Late Lower Upper)
open CutAudit (lt)
open WindowSlope (le area)
open RationalProgram (inv)
open LogPositivity0335 (interval)
open MovingWindow (atom)
open SignedOrderCore (weak)
open SymbolicResidual0015 (disp)
local notation "mulV" => RealLinear.mul

private theorem mulMono {d p q : Value} (D : 0<d.v) (H : le p q) : le (mulV d p) (mulV d q) := by
  change p.v*q.d≤q.v*p.d at H
  change (d.v*p.v)*(d.d*q.d)≤(d.v*q.v)*(d.d*p.d)
  have K := Int.mul_le_mul_of_nonneg_left H (Int.le_of_lt (Int.mul_pos D d.pos))
  simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using K

/-- Every late integral sample sees the same upper and lower linear
    gate on a fixed positive chart, irrespective of how many cells
    or which tags produced it. -/
theorem bounds {a b x y w : Value} {n : Nat} (A : 0<a.v)
    (AX : le a x) (XY : lt x y) (YB : le y b) (W : Late (interval x y) n w) :
    le (area x y (inv b)) w ∧ le w (area x y (inv a)) := by
  have X := ReciprocalOrder0330.pointPositive A AX
  have Y := ReciprocalOrder0330.pointPositive X (weak XY)
  have B := ReciprocalOrder0330.pointPositive Y YB
  have LL := (ReciprocalOrder0330.order_iff Y B).mpr YB
  have UU := (ReciprocalOrder0330.order_iff A X).mpr AX
  have D := RationalMeshMean0235.positiveGap XY
  have M {p q : Value} (H : le p q) : le (area x y p) (area x y q) := by
    simp only [TernarySecantControl0215.areaEq]
    exact mulMono D H
  have E := LogPositivity0335.bounds X W
  exact ⟨FamilyFTC.trans (M LL) E.1,FamilyFTC.trans E.2 (M UU)⟩

theorem unitLipschitz {x y w : Value} {n : Nat} (AX : le (atom 1) x)
    (XY : lt x y) (W : Late (interval x y) n w) : le w (disp x y) := by
  have H := (bounds (show 0<(atom 1).v by decide) AX XY (SignedOrderCore.refl _) W).2
  have E : AdjacentSplice.Same (area x y (inv (atom 1))) (disp x y) := by
    rw [TernarySecantControl0215.areaEq]
    change AdjacentSplice.Same (mulV (disp x y) (atom 1)) (disp x y)
    simp [AdjacentSplice.Same,RealLinear.mul,atom]
  exact GaugeReplay.carryLe rfl E H

#print axioms bounds
#print axioms unitLipschitz
end CoefficientPole.LogUniformSlope0340

namespace CoefficientPole.LogOrder0340
open ModulusZone (Value)
open RelationalTail (Lower Upper)
open CutAudit (lt)
open SignedOrderCore (weak)
open LogPositivity0335 (interval)
open MovingWindow (atom)
open EndpointMotion (add)
open AdjacentSplice (Same)

private theorem zeroRight (h : Value) : Same (add h (atom 0)) h := by
  simp [Same,add,AdjacentSplice.plus,atom]

theorem propagateLower {x y h : Value} (X : lt (atom 1) x) (Y : lt x y)
    (H : Lower (interval (atom 1) x) h) : Lower (interval (atom 1) y) h := by
  have P : 0<(atom 1).v := by decide
  have PX := ReciprocalOrder0330.pointPositive P (weak X)
  have RX := ReciprocalIntegrable0335.ready P X
  have C := MetricChart.core RX.1 RX.2
  obtain ⟨q,HQ,Q⟩ := C.left h H
  have J : lt h (add q (atom 0)) := by
    skip
    exact GaugeReplay.carryLt (zeroRight h) rfl
      (Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.strict_add HQ (atom 0))
  exact (((LogPositivity0335.cocycle P X Y).2 h).1).mpr
    ⟨q,atom 0,Q,LogPositivity0335.positiveArea PX Y,J⟩

theorem propagateUpper {x y h : Value} (X : lt (atom 1) x) (Y : lt x y)
    (H : Upper (interval (atom 1) y) h) : Upper (interval (atom 1) x) h := by
  have P : 0<(atom 1).v := by decide
  have RX := ReciprocalIntegrable0335.ready P X
  have RY := ReciprocalIntegrable0335.ready P (TubePatch.smaller X (weak Y))
  have CY := MetricChart.core RY.1 RY.2
  obtain ⟨t,TH,TU⟩ := CY.right h H
  exact ((MetricChart.core RX.1 RX.2).locate t h TH).resolve_left
    (fun TL => CY.apart t (propagateLower X Y TL) TU)

#print axioms propagateLower
#print axioms propagateUpper
end CoefficientPole.LogOrder0340
