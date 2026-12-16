import PointLocalSecantTelescope0445
import BarTransfer
set_option autoImplicit false
namespace CoefficientPole.PointLocalRationalConstant0445
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open WindowSlope (le)
open RealGrid (guess)
open ExpUniform0420 (HeightWindow)
open NamedGraph (Agree)
open PointLocalSecantGauge0445 (LocalDerivative)
open ZeroDerivativeUniform0430 (zeroGraph)

private theorem grow {a b x y : Value} {T : Point} (AX : le a x) (YB : le y b)
    (H : HeightWindow x y T) : HeightWindow a b T := by
  constructor
  · intro E
    exact H.1 (CutHost.right.mpr (CutAudit.up T.core AX (CutHost.right.mp E)))
  · intro E
    exact H.2 (CutHost.left.mpr (CutAudit.down T.core YB (CutHost.left.mp E)))

theorem restrict {G : RealTagTree0420.Graph} {P : Point → Point} {a b x y : Value}
    (D : LocalDerivative G P a b) (AX : le a x) (YB : le y b) : LocalDerivative G P x y := by
  intro T HT e E
  obtain ⟨m,M,Q⟩ := D T (grow AX YB HT) e E
  exact ⟨m,M,fun A B V HA HB S G0 L R => Q A B V (grow AX YB HA) (grow AX YB HB) S G0 L R⟩

/-- A single chart-level bisection bar supplies the proof on every
    strict rational subinterval, without a separate bar per query. -/
theorem agreeOnRationals {P : Point → Point} {a b x y : Value}
    (AB : lt a b) (B : GaugeBar.Bar a b) (D : LocalDerivative zeroGraph P a b)
    (AX : le a x) (XY : lt x y) (YB : le y b) :
    Agree (guess (P (rat x))) (guess (P (rat y))) :=
  PointLocalSecantTelescope0445.flat XY (BarTransfer.transfer AB B x y) (restrict D AX YB)

#print axioms restrict
#print axioms agreeOnRationals
end CoefficientPole.PointLocalRationalConstant0445
