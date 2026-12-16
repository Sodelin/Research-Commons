import DerivativeSeriesLimit0155
import DerivativeCofinalGuard0155
import CompletedDerivativeJet0150
import CompletedTaylorCleared0055
import FiniteHornerDerivative
set_option autoImplicit false
namespace CoefficientPole.CompletedActualDerivative0200
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Supply Cauchy)
open NamedContinuity (Center clip)
open MetricChart (Close)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open NamedBivariateQuotientCongr0035 (TailAway)
open NamedLeadingBivariate0010 (suffix)
open CompletedDerivativeJet0150 (derivativeName evaluatedDerivative)
open CompletedConvergenceAlias0110 (Converges)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicResidual0015 (disp)
open HigherQuotientRemainder0050 (slots evalSlots)
open FiniteHornerModulus (eval)
open FiniteHornerDerivative (weighted derivative)
open FiniteQuotientModulus (Control)
open ControlledQuotientJets0050 (ListControl slotControl)
open RationalProgram (Away)
open EndpointMotion (add)
open OrientedCut (neg)
open MovingWindow (atom)
open SignedOrderCore (positive mulPos)
local notation "M" => RealLinear.mul

def poly (p : Row) (l : Nat) (x y : Value) : Value := eval (disp x y) (slots p l x)
def polyDerivative (p : Row) (l : Nat) (x y : Value) : Value := eval (disp x y) (derivative (slots p l x))
def numerator (p q : Row) (l k : Nat) (x y : Value) : Value :=
  add (M (polyDerivative p l x y) (poly q k x y)) (neg (M (poly p l x y) (polyDerivative q k x y)))
def denominator (q : Row) (k : Nat) (x y : Value) : Value := M (poly q k x y) (poly q k x y)
def actual (p q : Row) (l k : Nat) := quotient (numerator p q l k) (denominator q k)
def name (p q : Row) (l k : Nat) (a b : Value) (X Y : Family) :=
  evaluate a b (actual p q l k) X Y

private theorem fixed {a b : Value} (c : Value) : Control (fun _ _ => c) a b := by
  have B := FiniteScalarModulus.major_bounds c
  refine ⟨⟨_,B.1,fun _ _ _ _ => B.2⟩,fun j J =>
    ⟨1,positive 0,fun _ _ _ _ _ _ _ _ _ _ => CanonicalSecant.same_near J rfl⟩⟩

private theorem weightedControl {a b : Value} {F : Value → Value → List Value}
    (C : ListControl a b F) (i : Nat) : ListControl a b (fun x y => weighted i (F x y)) := by
  induction C generalizing i with
  | nil => exact .nil
  | cons A _ ih => exact .cons (A.product (fixed (atom (Int.ofNat i)))) (ih (i+1))

private theorem derivativeControl {a b : Value} {F : Value → Value → List Value}
    (C : ListControl a b F) : ListControl a b (fun x y => derivative (F x y)) := by
  cases C with
  | nil => exact .nil
  | cons _ T => exact weightedControl T 1

theorem polyControl (p : Row) (l : Nat) {a b : Value} : Control (poly p l) a b :=
  CompletedTaylorCleared0055.evalControl (slotControl p l) CompletedTaylorCleared0055.dispControl

theorem polyDerivativeControl (p : Row) (l : Nat) {a b : Value} : Control (polyDerivative p l) a b :=
  CompletedTaylorCleared0055.evalControl (derivativeControl (slotControl p l)) CompletedTaylorCleared0055.dispControl

theorem numeratorControl (p q : Row) (l k : Nat) {a b : Value} : Control (numerator p q l k) a b :=
  ((polyDerivativeControl p l).product (polyControl q k)).sum
    ((polyControl p l).product (polyDerivativeControl q k)).reflect

theorem denominatorControl (q : Row) (k : Nat) {a b : Value} : Control (denominator q k) a b :=
  (polyControl q k).product (polyControl q k)

theorem completion (p q : Row) (l k : Nat) {a b : Value} {X Y : Family}
    (O : WindowSlope.le a b) (H : Center a b X) (HY : Center a b Y)
    {n : Int} (N : 0<n) (G : TailAway (suffix q k) a b X Y n) :
    Supply (name p q l k a b X Y) ∧ Cauchy (name p q l k a b X Y) := by
  obtain ⟨i,I⟩ := G
  apply NamedBivariateGuard0030.completion O H HY (numeratorControl p q l k) (denominatorControl q k) (mulPos N N)
  refine ⟨i,?_⟩
  rintro _ ⟨t,T,x,y,WX,WY,CX,CY,rfl⟩
  have D := SquarefreeGuardTransfer.same_away N (evalSlots q k x y).symm
    (I _ ⟨t,T,x,y,WX,WY,CX,CY,rfl⟩)
  exact SquarefreeGuardTransfer.away_product N N D D

theorem fromStock (p q : Row) (l k : Nat) {a b : Value} {X : Family}
    (O : WindowSlope.le a b) (H : Center a b X)
    {n : Int} (N : 0<n) (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ d : Int, 0<d ∧ ∀ Y, Center a b Y → Close d X Y →
      Supply (name p q l k a b X Y) ∧ Cauchy (name p q l k a b X Y) := by
  obtain ⟨d,D,K⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O H
  have N4 := mulPos (positive 1) (mulPos (positive 1) N)
  refine ⟨d,D,fun Y HY XY => ?_⟩
  obtain ⟨i,I⟩ := K Y HY XY
  exact completion p q l k O H HY N4 ⟨i,fun z W => I z (CompletedSuffixQuotient0030.lift W)⟩

theorem transport (p q : Row) (l k : Nat) {a b : Value} {X Y : Family}
    (O : WindowSlope.le a b) (H : Center a b X) (HY : Center a b Y)
    {n s L : Int} (N : 0<n) (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (S : 0<s) (A : TailAway (suffix q k) a b X Y s) (L0 : 0<L)
    (E : DerivativeCofinalGuard0155.LateError p q l k (actual p q l k) a b X Y L) :
    Supply (name p q l k a b X Y) ∧ Cauchy (name p q l k a b X Y) ∧
      Converges (fun j => derivativeName p q l k j a b X Y) (name p q l k a b X Y) := by
  obtain ⟨FS,FC⟩ := completion p q l k O H HY S A
  exact ⟨FS,FC,DerivativeCofinalGuard0155.transfer p q l k N O H HY G (actual p q l k) FC L0 E⟩


/-- On the derivative-series chart, the Cauchy-limit construction and the
    actual quotient-rule name agree once the rational residual estimate is
    certified. The estimate can hold only after a separate cutoff for
    each truncation order. -/
theorem identifyLimit (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n P Q : Int}
    (O : WindowSlope.le a b) (C : DerivativeSeriesChart0155.Chart p q l k a b X n P Q) :
    ∃ d : Int, 0<d ∧ ∀ Y, Center a b Y → Close d X Y →
      ∀ L : Int, 0<L → DerivativeCofinalGuard0155.LateError p q l k (actual p q l k) a b X Y L →
      NamedGraph.Agree (CompletedSequenceLimit0155.name (DerivativeSeriesLimit0155.series p q l k a b X Y))
        (name p q l k a b X Y) := by
  have C0 := C
  obtain ⟨HX,N0,_,_,G,_⟩ := C0
  obtain ⟨d,D,K⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N0 G O HX
  have N4 := mulPos (positive 1) (mulPos (positive 1) N0)
  refine ⟨d,D,fun Y HY XY L LP E => ?_⟩
  obtain ⟨i,I⟩ := K Y HY XY
  have U := transport p q l k O HX HY N0 G N4 ⟨i,fun z W => I z (CompletedSuffixQuotient0030.lift W)⟩ LP E
  have F (j : Nat) := CompletedDerivativeJet0150.complete p q l k j N0 O HX HY G
  exact CompletedSequenceLimit0155.unique _ (fun j => (F j).1) (fun j => (F j).2)
    (DerivativeSeriesLimit0155.uniform p q l k O HY C) U.2.2

#print axioms completion
#print axioms fromStock
#print axioms transport
#print axioms identifyLimit
end CoefficientPole.CompletedActualDerivative0200
