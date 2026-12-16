import ContinuousRegularization0040
import SymbolicQuotientIncrement0040
set_option autoImplicit false
namespace CoefficientPole.GuardedNextCoefficient0040
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center)
open RelationalTail (Family Late lower_cutoff Supply Cauchy)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateQuotientCongr0035 (TailAway)
open NamedBivariateGuard0030 (quotient)
open NamedLeadingBivariate0010 (suffix suffixControl)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicQuotientIncrement0040 (stock cross crossControl stockControl)
open MetricChart (Close)
open SignedOrderCore PairArithmetic

theorem stockGuard (q : Row) (k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
       TailAway (stock q k) a b X Y ((2*(2*n))*(2*n)) := by
  obtain ⟨m,P,S⟩ := ControlledCompletedPairs0030.nearbySuffixGuard q k N G O H
  obtain ⟨d,D⟩ := NamedLeadingBivariate0010.tailGuard q k N G O H
  have N2 := mulPos (positive 1) N
  have N4 := mulPos (positive 1) N2
  refine ⟨m,P,fun Y CY A => ?_⟩
  obtain ⟨e,E⟩ := S Y CY A
  refine ⟨max d e,?_⟩
  rintro _ ⟨i,I,x,y,WX,WY,CX,CY,rfl⟩
  have FX : Late (evaluate a b (suffix q k) X Y) (max d e) (suffix q k x y) :=
    ⟨i,I,x,y,WX,WY,CX,CY,rfl⟩
  have FY : Late (NamedBridge0005.joint a b (suffix q k) X) d (suffix q k x x) :=
    ⟨i,Nat.le_trans (Nat.le_max_left ..) I,x,x,WX,WX,CX,CX,rfl⟩
  exact SquarefreeGuardTransfer.away_product N4 N2
    (E _ (lower_cutoff (Nat.le_max_right ..) (CompletedSuffixQuotient0030.lift FX))) (D _ FY)

/-- Exact next-coefficient candidate at any independently completed point
    in a neighborhood, with its reciprocal guard derived from the same
    stocked denominator slot. -/
theorem supplied (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Supply (evaluate a b (quotient (cross p q l k) (stock q k)) X Y) ∧
      Cauchy (evaluate a b (quotient (cross p q l k) (stock q k)) X Y) := by
  obtain ⟨m,P,S⟩ := stockGuard q k N O H G
  have N2 := mulPos (positive 1) N
  have N4 := mulPos (positive 1) N2
  exact ⟨m,P,fun Y CY A => SymbolicQuotientIncrement0040.candidateCompletion p q l k
    O H CY (mulPos N4 N2) (S Y CY A)⟩

#print axioms stockGuard
#print axioms supplied
end CoefficientPole.GuardedNextCoefficient0040

namespace CoefficientPole.GuardedNextCoefficient0040
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center clip)
open RelationalTail (Family)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicQuotientIncrement0040 (stock cross crossControl stockControl)
open MetricChart (Close)
open SignedOrderCore PairArithmetic

/-- The divided-read candidate at a moving completed endpoint converges
    to its diagonal completion. A common guard follows from the single
    stocked slot, not from an assumed denominator bound on a chart. -/
theorem continuous (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) (j : Int) (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Close j (evaluate a b (quotient (cross p q l k) (stock q k)) X Y)
              (evaluate a b (quotient (cross p q l k) (stock q k)) X X) := by
  obtain ⟨s,S,D⟩ := stockGuard q k N O H G
  have N2 := mulPos (positive 1) N
  have C := mulPos (mulPos (positive 1) N2) N2
  have J2 := mulPos (positive 1) J
  have CF := crossControl (a:=a) (b:=b) p q l k
  have CG := stockControl (a:=a) (b:=b) q k
  obtain ⟨L,LP,FB⟩ := CF.bound
  obtain ⟨u,U,A⟩ := ContinuousRegularization0040.atCenter _ CF H (mulPos J2 C)
  obtain ⟨v,V,B⟩ := ContinuousRegularization0040.atCenter _ CG H
    (mulPos (mulPos J2 LP) (mulPos C C))
  let m := max s (max u v)
  have sm : s≤m := Int.le_max_left ..
  have um : u≤m := Int.le_trans (Int.le_max_left ..) (Int.le_max_right ..)
  have vm : v≤m := Int.le_trans (Int.le_max_right ..) (Int.le_max_right ..)
  have Diag := D X H (NamedContinuity.close_of_agree ⟨H.2.1,H.2.1⟩ S)
  exact ⟨m,Int.lt_of_lt_of_le S sm,fun Y CY EY =>
    GuardedQuotientClose0040.compare FB C J (D Y CY (clip S sm EY)) Diag
      (A Y CY (clip U um EY)) (B Y CY (clip V vm EY))⟩

#print axioms continuous
end CoefficientPole.GuardedNextCoefficient0040
