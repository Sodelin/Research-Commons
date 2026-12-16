import ActualLogDerivative0410
import ReciprocalSecantSwap0410
import ProductReciprocal0405
import CompletedDeductiveExp0400
import CompletedExpContinuity0415
import CompletedExpOrder0400
import SignedSecantRecode0415
import ExponentialProduct0405
set_option autoImplicit false
namespace CoefficientPole.ActualExpDerivative0415
open ModulusZone (Value)
open CutHost (Point rat less)
open CutAudit (lt)
open ClosureTag (Inside)
open MetricChart (Close)
open MovingWindow (atom)
open NamedGraph (Agree)
open RelationalTail (Late lower_cutoff)
open RealGrid (guess)
open IntrinsicDirectedAnchor (intrinsic)
open ReciprocalIntegrable0335 (graph)
open RationalProgram (inv)
open CompletedRationalCoordinate0330 (reciprocal recipLate)
open CompletedDeductiveExp0400 (exp)

private theorem double {j : Int} (J : 0<j) : 0<2*j :=
  Int.mul_pos (show (0:Int)<2 by decide) J

def inverseSecant {a b : Value} {X Y : Point}
    (HO : Inside a b (rat (atom 1))) (HX : Inside a b X) (HY : Inside a b Y) : RelationalTail.Family :=
  SignedQuotient.rate (intrinsic graph HO HX) (guess X) (intrinsic graph HO HY) (guess Y)

theorem reciprocalReadout {X : Point} {a b : Value} (A : 0<a.v) (B : 0<b.v)
    (L : X.L a) (U : X.U b) :
    Agree (reciprocal (guess (LogDerivative0410.reciprocal A B L U))) (guess X) := by
  let D := guess (LogDerivative0410.reciprocal A B L U)
  have RD := RealGrid.ready (LogDerivative0410.reciprocal A B L U)
  have RX := RealGrid.ready X
  have P : RelationalTail.Lower D (atom 0) :=
    (RealGrid.tests (LogDerivative0410.reciprocal A B L U) (atom 0)).1.mpr (.inl (by decide))
  obtain ⟨k,K,⟨n,N⟩,_⟩ := ReciprocalDerivativeMargin0410.modulus RD.1 P
  have R := CompletedRationalCoordinate0330.reciprocalReady RD.1 RD.2 K ⟨n,fun z Z => .inl (N z Z)⟩
  apply CofinalSameAgreement0215.agree R.2 RX.2
  intro i
  obtain ⟨x,XP,X,Y⟩ := ProductReciprocal0405.cofinal A B L U i
  exact ⟨inv (inv x),x,recipLate.mpr ⟨inv x,Y,rfl⟩,X,by rw [ReciprocalOrder0330.involution XP]; rfl⟩

private theorem transferPositive {a b : Value} {X Y : Point}
    (A : 0<a.v) (AB : lt a b) (HO : Inside a b (rat (atom 1)))
    (HX : Inside a b X) (HY : Inside a b Y) (XY : less X Y)
    {F : RelationalTail.Family} {j : Int} (C : Close j F (reciprocal (ActualLogDerivative0410.secant HO HX HY))) :
    Close j F (inverseSecant HO HX HY) := by
  obtain ⟨k,K,n,N⟩ := WindowRate.wide XY
  obtain ⟨l,L,m,M⟩ := RepresentedLogBracket0340.logStrict A AB HO HX HY ⟨HX.1,XY,HY.2⟩
  obtain ⟨d,D⟩ := C
  let t := max d (max n m)
  have TD := Nat.le_max_left d (max n m)
  have TN := Nat.le_trans (Nat.le_max_left n m) (Nat.le_max_right d (max n m))
  have TM := Nat.le_trans (Nat.le_max_right n m) (Nat.le_max_right d (max n m))
  refine ⟨t,fun u v U V => ?_⟩
  obtain ⟨z,Z,R⟩ := ReciprocalSecantSwap0410.backward
    (fun x y X Y => RelationalTail.pos K (N x y (lower_cutoff TN X) (lower_cutoff TN Y)))
    (fun f g F G => RelationalTail.pos L (M f g (lower_cutoff TM F) (lower_cutoff TM G))) V
  exact D u v (lower_cutoff TD U) (recipLate.mpr ⟨z,lower_cutoff TD Z,R⟩)

/-- At a completed positive point, the inverse of the actual log has
    derivative equal to that point. The secant height names are the
    represented integral log readouts; a later semantic recode can
    replace them with any names of the same two completed heights. -/
theorem inverseLocal {a b : Value} {T : Point} (A : 0<a.v) (B : 0<b.v)
    (L : T.L a) (U : T.U b) (HO : Inside a b (rat (atom 1))) :
    ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ X Y,
      ∀ (HX : Inside a b X) (HY : Inside a b Y),
        (less X Y ∨ less Y X) →
        Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
        Close j (guess T) (inverseSecant HO HX HY) := by
  intro j J
  let D := guess (LogDerivative0410.reciprocal A B L U)
  let AB := CutAudit.separated T.core L U
  have RD := RealGrid.ready (LogDerivative0410.reciprocal A B L U)
  have P : RelationalTail.Lower D (atom 0) :=
    (RealGrid.tests (LogDerivative0410.reciprocal A B L U) (atom 0)).1.mpr (.inl (by decide))
  obtain ⟨k,K,G,Q⟩ := ReciprocalDerivativeMargin0410.modulus RD.1 P
  obtain ⟨r,R,V⟩ := Q (2*j) (double J)
  obtain ⟨m,M,W⟩ := ActualLogDerivative0410.limit A B L U HO r R
  have T0 := NamedContinuity.close_of_agree (show Agree (guess T) (reciprocal D) from
    let E := reciprocalReadout A B L U
    ⟨E.2,E.1⟩) (double J)
  have RS := (CompletedRationalCoordinate0330.reciprocalReady RD.1 RD.2 K
    (by obtain ⟨n,N⟩ := G; exact ⟨n,fun d D => .inl (N d D)⟩)).1
  have forward : ∀ X Y, ∀ (HX : Inside a b X) (HY : Inside a b Y), less X Y →
      Close m (guess T) (guess X) → Close m (guess T) (guess Y) →
      Close j (guess T) (inverseSecant HO HX HY) := by
    intro X Y HX HY XY CX CY
    have S := (V _ (NamedContinuity.reverse (W X Y HX HY XY CX CY))).2
    have C := NamedContinuity.join RS T0 (NamedContinuity.reverse S)
    exact transferPositive A AB HO HX HY XY C
  refine ⟨m,M,fun X Y HX HY E CX CY => ?_⟩
  rcases E with F|R
  · exact forward X Y HX HY F CX CY
  · exact SignedQuotient.change_side.mpr (forward Y X HY HX R CY CX)

/-- Arbitrary completed inputs to exp. The two height endpoints may
    move independently toward T and may approach in either order.
    The intrinsic log height at each exponential output is used as the
    denominator name; it already agrees with the original height. -/
theorem actualChart {T : Point} :
    ∃ (a b : Value) (A : 0<a.v) (AB : lt a b), ∃ HO : Inside a b (rat (atom 1)),
      ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ U V,
        (less U V ∨ less V U) →
        Close m (guess T) (guess U) → Close m (guess T) (guess V) →
        ∃ (HU : Inside a b (exp U)) (HV : Inside a b (exp V)),
          Close j (guess (exp T)) (inverseSecant HO HU HV) := by
  let X := exp T
  obtain ⟨a,b,A,A1,B1,L,U⟩ := CompletedExpCut0400.chart T
  have B := ReciprocalOrder0330.pointPositive A (Int.le_of_lt (CutAudit.separated X.core L U))
  let HO := ChartFreeDirectedFTC.inside_rat (Int.le_of_lt A1) (Int.le_of_lt B1)
  refine ⟨a,b,A,CutAudit.separated X.core L U,HO,?_⟩
  intro j J
  obtain ⟨m,M,P⟩ := inverseLocal A B L U HO j J
  obtain ⟨w,W,Q⟩ := MetricChart.slack (RealGrid.supply X) (RealGrid.lower L) (RealGrid.upper U)
  let c := max m w
  have MC := Int.le_max_left m w
  have WC := Int.le_max_right m w
  obtain ⟨k,K,H⟩ := CompletedExpContinuity0415.continuous T (Int.lt_of_lt_of_le M MC)
  refine ⟨k,K,fun Y Z YZ YT ZT => ?_⟩
  have CY := H Y YT
  have CZ := H Z ZT
  have GY := Q _ (NamedContinuity.clip W WC CY)
  have GZ := Q _ (NamedContinuity.clip W WC CZ)
  let HY := ProductChart0405.insideFromCuts ((RealGrid.tests (exp Y) a).1.mp GY.1)
    ((RealGrid.tests (exp Y) b).2.mp GY.2)
  let HZ := ProductChart0405.insideFromCuts ((RealGrid.tests (exp Z) a).1.mp GZ.1)
    ((RealGrid.tests (exp Z) b).2.mp GZ.2)
  exact ⟨HY,HZ,P (exp Y) (exp Z) HY HZ (YZ.imp CompletedExpOrder0400.strict CompletedExpOrder0400.strict)
    (NamedContinuity.clip M MC CY) (NamedContinuity.clip M MC CZ)⟩

theorem actual {T : Point} :
    ∃ a b : Value, ∃ HO : Inside a b (rat (atom 1)),
      ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ U V,
        (less U V ∨ less V U) →
        Close m (guess T) (guess U) → Close m (guess T) (guess V) →
        ∃ (HU : Inside a b (exp U)) (HV : Inside a b (exp V)),
          Close j (guess (exp T)) (inverseSecant HO HU HV) := by
  obtain ⟨a,b,_,_,HO,E⟩ := actualChart (T:=T)
  exact ⟨a,b,HO,E⟩

def secant (U V : Point) : RelationalTail.Family :=
  SignedQuotient.rate (guess U) (guess (exp U)) (guess V) (guess (exp V))

private theorem actualSupply {X F Y G : RelationalTail.Family}
    (SX : RelationalTail.Supply X) (SF : RelationalTail.Supply F)
    (SY : RelationalTail.Supply Y) (SG : RelationalTail.Supply G)
    (XY : AnchoredMean.Up X Y ∨ AnchoredMean.Up Y X) :
    RelationalTail.Supply (SignedQuotient.rate X F Y G) := by
  have pos {X F Y G : RelationalTail.Family}
      (SX : RelationalTail.Supply X) (SF : RelationalTail.Supply F)
      (SY : RelationalTail.Supply Y) (SG : RelationalTail.Supply G)
      (E : AnchoredMean.Up X Y) :
      RelationalTail.Supply (SignedQuotient.rate X F Y G) := by
    obtain ⟨n,N⟩ := SignedQuotient.positive E F G
    let S := PrimitiveRate.supply SX SF SY SG E
    intro i
    obtain ⟨z,Z⟩ := S (max n i)
    exact ⟨z,lower_cutoff (Nat.le_max_right ..) ((N _ (Nat.le_max_left ..) z).mpr Z)⟩
  rcases XY with L|R
  · exact pos SX SF SY SG L
  · intro n
    obtain ⟨z,Z⟩ := pos SY SG SX SF R n
    exact ⟨z,SignedQuotient.late.mpr (SignedQuotient.reverse (SignedQuotient.late.mp Z))⟩

/-- Derivative of the actual completed exp: its secant is computed
    from the original height names and the actual output names, with
    independently moving endpoints on either side. No log proxy remains. -/
theorem derivative (T : Point) :
    ∀ j : Int, 0<j → ∃ m : Int, 0<m ∧ ∀ U V,
      (less U V ∨ less V U) →
      Close m (guess T) (guess U) → Close m (guess T) (guess V) →
      Close j (guess (exp T)) (secant U V) := by
  obtain ⟨a,b,A,AB,HO,H⟩ := actualChart (T:=T)
  intro j J
  have J2 := double J
  obtain ⟨m,M,K⟩ := H (2*j) J2
  refine ⟨m,M,fun U V UV CU CV => ?_⟩
  obtain ⟨HU,HV,Q⟩ := K U V UV CU CV
  have I := ReciprocalIntegrable0335.integrable A AB
  have RU := RealGrid.ready U
  have RV := RealGrid.ready V
  have XU := RealGrid.ready (exp U)
  have XV := RealGrid.ready (exp V)
  have LU := LogSeamCuts0345.ready I HO HU
  have LV := LogSeamCuts0345.ready I HO HV
  have OU := ExponentialProduct0405.rateOn A AB HO HU (CompletedDeductiveExp0400.every U)
  have OV := ExponentialProduct0405.rateOn A AB HO HV (CompletedDeductiveExp0400.every V)
  have EU := NamedGraph.trans (CutHost.name_exact U).1 OU (CompletedExpContinuity0415.nameGuess U)
  have EV := NamedGraph.trans (CutHost.name_exact V).1 OV (CompletedExpContinuity0415.nameGuess V)
  have Up := UV.imp WindowRate.wide WindowRate.wide
  have EU' : Agree (guess U) (intrinsic graph HO HU) := ⟨EU.2,EU.1⟩
  have EV' : Agree (guess V) (intrinsic graph HO HV) := ⟨EV.2,EV.1⟩
  have R : Agree (secant U V) (inverseSecant HO HU HV) :=
    SignedSecantRecode0415.either RU XU RV XV LU XU LV XV Up EU' ⟨XU.2,XU.2⟩ EV' ⟨XV.2,XV.2⟩
  have Up' := Up.imp (fun P => SignedSecantRecode0415.up RU.1 RV.1 P EU' EV')
    (fun P => SignedSecantRecode0415.up RV.1 RU.1 P EV' EU')
  have S := actualSupply LU.1 XU.1 LV.1 XV.1 Up'
  exact NamedContinuity.join S Q (NamedContinuity.close_of_agree ⟨R.2,R.1⟩ J2)

#print axioms derivative
#print axioms actual
#print axioms reciprocalReadout
#print axioms inverseLocal
end CoefficientPole.ActualExpDerivative0415
