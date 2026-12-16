import LogDerivative0410
import AnchoredRateCongruence0410
set_option autoImplicit false
namespace CoefficientPole.ActualLogDerivative0410
open ModulusZone (Value)
open CutHost (Point rat)
open WindowSlope (le)
open CutAudit (lt)
open ClosureTag (Inside)
open MovingWindow (atom)
open MetricChart (Close)
open NamedGraph (Agree)
open RealGrid (guess)
open IntrinsicDirectedAnchor (intrinsic anchor_left)
open ReciprocalIntegrable0335 (graph integrable)
open CalibrationCharacterization (Ready)

def secant {a b : Value} {X Y : Point}
    (HO : Inside a b (rat (atom 1))) (HX : Inside a b X) (HY : Inside a b Y) : RelationalTail.Family :=
  SignedQuotient.rate (guess X) (intrinsic graph HO HX) (guess Y) (intrinsic graph HO HY)

/-- The primitive's actual anchored difference quotient has the same
    positive oriented reading as the local reciprocal integral rate. -/
theorem matchesRate {a b : Value} {X Y : Point} (A : 0<a.v) (AB : lt a b)
    (HO : Inside a b (rat (atom 1))) (HX : Inside a b X) (HY : Inside a b Y)
    (S : RealWindow.Span a b X Y) :
    Agree (PrimitiveRate.formed (guess X) (intrinsic graph HO HX) (guess Y) (intrinsic graph HO HY))
      (WindowRate.rate graph a b X Y) := by
  have I := integrable A AB
  let F := intrinsic graph HO HX
  let G := intrinsic graph HO HY
  let D := intrinsic graph HX HY
  let R := RealWindow.readings graph a b X Y
  have RF := LogSeamCuts0345.ready I HO HX
  have RG := LogSeamCuts0345.ready I HO HY
  have RD := LogSeamCuts0345.ready I HX HY
  have RR := WindowRate.restriction I.1 I.2 S
  have N := CompletedLogDifference0400.representedDifference A AB HO HX HY
    (show Agree F F from ⟨RF.2,RF.2⟩) (show Agree G G from ⟨RG.2,RG.2⟩)
  have P := PaddedAnchorChart.strict (anchor_left a) I HX HY S
  have Z := AnchoredRateCongruence0410.subZero RR
  have E := NamedGraph.trans RR.1 (NamedGraph.trans RD.1 ⟨N.2,N.1⟩ P) ⟨Z.2,Z.1⟩
  exact AnchoredRateCongruence0410.congr (RealGrid.ready X) (RealGrid.ready Y) RF RG
    AnchoredRateCongruence0410.zeroReady RR (WindowRate.wide S.2.1) E

/-- The derivative of the actual represented log is the actual
    reciprocal. Both secant endpoints may vary independently,
    can lie on either side, and need only be positively separated
    from one another, not from the center. -/
theorem limit {a b : Value} {T : Point} (A : 0<a.v) (B : 0<b.v)
    (L : T.L a) (U : T.U b) (HO : Inside a b (rat (atom 1))) :
    ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ X Y,
      ∀ (HX : Inside a b X) (HY : Inside a b Y),
        CutHost.less X Y → Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
        Close j (guess (LogDerivative0410.reciprocal A B L U)) (secant HO HX HY) := by
  intro j J
  have J2 := Int.mul_pos (show (0:Int)<2 by decide) J
  obtain ⟨m,M,K⟩ := LogDerivative0410.limit A B L U (2*j) J2
  refine ⟨m,M,fun X Y HX HY XY TX TY => ?_⟩
  have S : RealWindow.Span a b X Y := ⟨HX.1,XY,HY.2⟩
  have AB := CutAudit.separated T.core L U
  have I := integrable A AB
  have RR := WindowRate.ready (WindowRate.restriction I.1 I.2 S)
  have R := (K X Y S TX TY).1
  have P := matchesRate A AB HO HX HY S
  have E := NamedContinuity.close_of_agree (show Agree (WindowRate.rate graph a b X Y)
    (PrimitiveRate.formed (guess X) (intrinsic graph HO HX) (guess Y) (intrinsic graph HO HY))
    from ⟨P.2,P.1⟩) J2
  have C := NamedContinuity.join RR.1 R E
  have Up := WindowRate.wide XY
  obtain ⟨n,N⟩ := SignedQuotient.positive Up (intrinsic graph HO HX) (intrinsic graph HO HY)
  obtain ⟨k,K⟩ := C
  exact ⟨max k n,fun u v U V => K u v (RelationalTail.lower_cutoff (Nat.le_max_left ..) U)
    (RelationalTail.lower_cutoff (Nat.le_max_left ..) ((N _ (Nat.le_max_right ..) v).mp V))⟩

/-- The same quotient and limit work if the two supplied endpoint names
    are presented in the opposite order. Only actual coincidence is
    excluded, not a direction or sidedness convention. -/
theorem limitEither {a b : Value} {T : Point} (A : 0<a.v) (B : 0<b.v)
    (L : T.L a) (U : T.U b) (HO : Inside a b (rat (atom 1))) :
    ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ X Y,
      ∀ (HX : Inside a b X) (HY : Inside a b Y),
        (CutHost.less X Y ∨ CutHost.less Y X) →
        Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
        Close j (guess (LogDerivative0410.reciprocal A B L U)) (secant HO HX HY) := by
  intro j J
  obtain ⟨m,M,K⟩ := limit A B L U HO j J
  refine ⟨m,M,fun X Y HX HY E TX TY => ?_⟩
  rcases E with F|R
  · exact K X Y HX HY F TX TY
  · exact SignedQuotient.change_side.mpr (K Y X HY HX R TY TX)

theorem chartOfPositive {T : Point} (T0 : CutHost.less (rat (atom 0)) T) :
    ∃ (a b : Value) (A : 0<a.v) (B : 0<b.v) (L : T.L a) (U : T.U b),
      le a (atom 1) ∧ le (atom 1) b := by
  obtain ⟨p,P,PL⟩ := T0
  obtain ⟨q,QU⟩ := T.right
  change (0:Int)*p.d<p.v*1 at P
  simp only [Int.zero_mul,Int.mul_one] at P
  have LL : ∃ a : Value, 0<a.v ∧ T.L a ∧ le a (atom 1) := by
    by_cases H : le p (atom 1)
    · exact ⟨p,P,PL,H⟩
    · exact ⟨atom 1,by decide,CutAudit.down T.core (Int.le_of_lt (Int.lt_of_not_ge H)) PL,Int.le_refl _⟩
  have UU : ∃ b : Value, T.U b ∧ le (atom 1) b := by
    by_cases H : le (atom 1) q
    · exact ⟨q,QU,H⟩
    · exact ⟨atom 1,CutAudit.up T.core (Int.le_of_lt (Int.lt_of_not_ge H)) QU,Int.le_refl _⟩
  obtain ⟨a,A,L,A1⟩ := LL
  obtain ⟨b,U,B1⟩ := UU
  have B := ReciprocalOrder0330.pointPositive A (Int.le_of_lt (CutAudit.separated T.core L U))
  exact ⟨a,b,A,B,L,U,A1,B1⟩

/-- Every positive completed point has an actual logarithm derivative
    on a chart containing the unit anchor, with no chart supplied. -/
theorem everyPositive {T : Point} (T0 : CutHost.less (rat (atom 0)) T) :
    ∃ (a b : Value) (A : 0<a.v) (B : 0<b.v) (L : T.L a) (U : T.U b)
      (HO : Inside a b (rat (atom 1))),
      ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ X Y,
        ∀ (HX : Inside a b X) (HY : Inside a b Y),
          (CutHost.less X Y ∨ CutHost.less Y X) →
          Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
          Close j (guess (LogDerivative0410.reciprocal A B L U)) (secant HO HX HY) := by
  obtain ⟨a,b,A,B,L,U,A1,B1⟩ := chartOfPositive T0
  let HO := ChartFreeDirectedFTC.inside_rat A1 B1
  exact ⟨a,b,A,B,L,U,HO,limitEither A B L U HO⟩

#print axioms limitEither
#print axioms everyPositive
#print axioms matchesRate
#print axioms limit
end CoefficientPole.ActualLogDerivative0410
