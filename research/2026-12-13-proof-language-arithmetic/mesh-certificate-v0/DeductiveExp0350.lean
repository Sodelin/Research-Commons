import LogInverseBracket0350
import ExpRepresented0350
import CertifiedExp0350
import LogDyadicHeight0345
import LogChartIndependence0350
set_option autoImplicit false
namespace CoefficientPole.DeductiveExp0350
open ModulusZone (Value)
open CutAudit (lt)
open CutHost (Point rat less)
open ClosureTag (Inside)
open NamedGraph (Agree constant)
open WindowSlope (le)
open MovingWindow (atom)
open RelationalTail (Lower Upper)
open LogPositivity0335 (interval)
open LogInverseBracket0350 (Bracket)
open ExpRepresented0350 (LocalTests homeOrigin)
open ReciprocalIntegrable0335 (graph integrable)
open IntrinsicDirectedAnchor (intrinsic)
open SignedOrderCore (weak refl)

abbrev one := atom 1
abbrev left := LogDyadicHeight0345.left
abbrev right := LogDyadicHeight0345.right

theorem bracket (h : Value) (H : 0<h.v) : Bracket h (left h) (right h) := by
  obtain ⟨L,R,U,W⟩ := LogDyadicHeight0345.arbitraryPositive h H
  exact ⟨L,R,U,W⟩

/-- Positive rational height to a completed point, with explicit rational
    bracketing. No choice of a sequence or prior exponential is used. -/
def exp (h : Value) (H : 0<h.v) : Point := LogInverseBracket0350.point (bracket h H)

theorem tests (h : Value) (H : 0<h.v) : LocalTests h (left h) (right h) (exp h H) := by
  let B := bracket h H
  exact ⟨LogInverseBracket0350.aMem B,LogInverseBracket0350.bMem B,
    fun x W X => (LogInverseBracket0350.allL B (LogInverseBracket0350.inputAboveOne B W)).mp X,
    fun x W X => (LogInverseBracket0350.allU B (LogInverseBracket0350.inputAboveOne B W)).mp X⟩

def origin (h : Value) (H : 0<h.v) : Inside one (right h) (rat one) :=
  homeOrigin (bracket h H).start (bracket h H).ordered

def endpoint (h : Value) (H : 0<h.v) : Inside one (right h) (exp h H) :=
  ExpRepresented0350.inside (weak (bracket h H).start) (refl _) (tests h H)

theorem value (h : Value) (H : 0<h.v) :
    Agree (intrinsic graph (origin h H) (endpoint h H)) (constant h) :=
  ExpRepresented0350.exact (bracket h H).start (bracket h H).ordered (tests h H)

theorem positive (h : Value) (H : 0<h.v) : less (rat one) (exp h H) := by
  have B := bracket h H
  exact CutHost.left.mpr (CutAudit.down (exp h H).core (weak B.start) (tests h H).left)

theorem rightPositive (h : Value) (H : 0<h.v) : lt one (right h) :=
  TubePatch.smaller (bracket h H).start (weak (bracket h H).ordered)

theorem tagged (h : Value) (H : 0<h.v) :
    Agree (RealWindow.readings graph one (right h) (rat one) (exp h H)) (constant h) := by
  have I := integrable (by decide : 0<one.v) (rightPositive h H)
  have S : RealWindow.Span one (right h) (rat one) (exp h H) :=
    ⟨(origin h H).1,positive h H,(endpoint h H).2⟩
  have V := PaddedAnchorChart.directed_read (IntrinsicDirectedAnchor.anchor_left one)
    I (origin h H) (endpoint h H) (DirectedWindowCalculus.Orientation.forward S)
  exact NamedGraph.trans (LogSeamCuts0345.ready I (origin h H) (endpoint h H)).1 ⟨V.2,V.1⟩ (value h H)

theorem uniqueOnAnyRightChart (h : Value) (H : 0<h.v) {d : Value} {X : Point}
    (D : lt one d) (O : Inside one d (rat one)) (X0 : Inside one d X)
    (E : Agree (intrinsic graph O X0) (constant h)) : CutHost.Same (exp h H) X :=
  LogChartIndependence0350.fixedAnchorHeight (rightPositive h H) D (origin h H) O
    (endpoint h H) X0 (value h H) E

theorem atOne : CutHost.Same (exp one (by decide)) DeductiveEuler0340.e :=
  LogInverseBracket0350.unique (bracket one (by decide)) DeductiveEuler0340.e
    (fun _ X => DeductiveEuler0340.rationalBelow X) (fun _ X => DeductiveEuler0340.rationalAbove X)

theorem strict {h g : Value} (H : 0<h.v) (G : 0<g.v) (HG : lt h g) :
    less (exp h H) (exp g G) :=
  CertifiedExp0350.strict (bracket h H) (bracket g G) HG

theorem order {h g : Value} (H : 0<h.v) (G : 0<g.v) :
    less (exp h H) (exp g G) ↔ lt h g :=
  CertifiedExp0350.order (bracket h H) (bracket g G)

theorem equalIff {h g : Value} (H : 0<h.v) (G : 0<g.v) :
    CutHost.Same (exp h H) (exp g G) ↔ AdjacentSplice.Same h g :=
  CertifiedExp0350.equalIff (bracket h H) (bracket g G)

def expZero : Point := rat one

theorem zeroValue {d : Value} (D : lt one d) :
    let h := ChartFreeDirectedFTC.inside_rat (refl _) (weak D)
    Agree (intrinsic graph h h) (constant (atom 0)) :=
  LogChartIndependence0350.zero (by decide : 0<one.v) D _

#print axioms order
#print axioms equalIff
#print axioms strict
#print axioms zeroValue
#print axioms exp
#print axioms value
#print axioms tagged
#print axioms uniqueOnAnyRightChart
#print axioms atOne
end CoefficientPole.DeductiveExp0350
