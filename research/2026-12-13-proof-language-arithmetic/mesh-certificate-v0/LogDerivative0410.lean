import ProductReciprocal0405
import WindowFTC
set_option autoImplicit false
namespace CoefficientPole.LogDerivative0410
open ModulusZone (Value)
open CutHost (Point rat)
open CutAudit (lt)
open WindowSlope (le)
open ClosureTag (Inside)
open RationalDensity (Band)
open RationalProgram (inv)
open MovingWindow (atom)
open ReciprocalIntegrable0335 (graph integrable)
open ReciprocalOrder0330 (pointPositive invPositive involution order_iff)
open IntrinsicDirectedAnchor (intrinsic)

abbrev reciprocal {T : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v)
    (L : T.L a) (U : T.U b) : Point := ReciprocalCutPoint0350.point A B L U

/-- The rational reciprocal tags lie between every pair of lower and
    upper tests of the actual completed reciprocal point. -/
theorem law {T : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v)
    (L : T.L a) (U : T.U b) : WindowFTC.Law graph a b T (reciprocal A B L U) := by
  intro l u VL VU
  have UP : 0<u.v := VU.1
  have TP := (ReciprocalCutPoint0350.upper A B L U UP).mp VU
  have R {x w : Value} (AX : le a x) (PX : lt (inv u) x) (H : graph x w) : le w u := by
    have C := (order_iff (invPositive UP) (pointPositive A AX)).mpr (Int.le_of_lt PX)
    rw [involution UP] at C
    exact GaugeReplay.carryLe H rfl C
  by_cases LP : 0<l.v
  · have TQ := (ReciprocalCutPoint0350.lower A B L U LP).mp VL
    refine ⟨inv u,inv l,TP,TQ,fun x w AX XB PX XQ H => ⟨?_,R AX PX H⟩⟩
    have C := (order_iff (pointPositive A AX) (invPositive LP)).mpr (Int.le_of_lt XQ)
    rw [involution LP] at C
    exact GaugeReplay.carryLe rfl H C
  · refine ⟨inv u,b,TP,U,fun x w AX _ PX _ H => ⟨?_,R AX PX H⟩⟩
    apply GaugeReplay.carryLe (x:=l) (y:=inv x) rfl H
    exact Int.le_trans (Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_not_gt LP)
      (Int.le_of_lt (inv x).pos)) (Int.le_of_lt (Int.mul_pos (invPositive (pointPositive A AX)) l.pos))

/-- Actual represented logarithmic derivative at any positive
    completed point, with independently moving secant endpoints. -/
theorem limit {T : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v)
    (L : T.L a) (U : T.U b) : WindowFTC.Limit graph a b T (reciprocal A B L U) := by
  have I := integrable A (CutAudit.separated T.core L U)
  exact WindowFTC.limit I.1 I.2 (law A B L U)

theorem limitStrictBands {T : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v)
    (L : T.L a) (U : T.U b) {l u : Value}
    (VL : (reciprocal A B L U).L l) (VU : (reciprocal A B L U).U u) :
    ∃ p q, T.L p ∧ T.U q ∧ ∀ X Y, RealWindow.Span a b X Y → X.L p → Y.U q →
      RelationalTail.Lower (WindowRate.rate graph a b X Y) l ∧
      RelationalTail.Upper (WindowRate.rate graph a b X Y) u ∧
      ∀ Z, RealWindow.Span a b Z X →
        RelationalTail.Lower (WindowRate.secant graph a b Z X Y) l ∧
        RelationalTail.Upper (WindowRate.secant graph a b Z X Y) u := by
  have I := integrable A (CutAudit.separated T.core L U)
  exact WindowFTC.strict I.1 I.2 (law A B L U) VL VU

#print axioms law
#print axioms limit
#print axioms limitStrictBands
end CoefficientPole.LogDerivative0410
