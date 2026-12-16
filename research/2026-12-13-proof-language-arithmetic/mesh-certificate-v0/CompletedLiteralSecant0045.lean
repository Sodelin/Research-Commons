import ExactDividedRead0045
import NamedIncrementTransport0045
import CompletedPoleParity0045
import GuardedNextCoefficient0040
set_option autoImplicit false
namespace CoefficientPole.CompletedLiteralSecant0045
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open NamedContinuity (Center clip)
open RelationalTail (Family Supply Cauchy)
open NamedGraph (Agree constant)
open MetricChart (Close)
open NamedBivariatePolynomial0030 (evaluate)
open NamedBivariateGuard0030 (quotient)
open NamedBivariateQuotientCongr0035 (TailAway)
open NamedLeadingBivariate0010 (suffix)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicQuotientIncrement0040 (cross stock)
open SymbolicResidual0015 (disp)
open AdjacentSplice (Same)
open SignedOrderCore PairArithmetic

theorem separated {a b : Value} {X Y : Family}
    (CX : Center a b X) (CY : Center a b Y) (A : IsolatedPoleGuard0035.Apart X Y) :
    ∃ i : Nat, ∀ x y, Close (Int.ofNat i+1) X (constant x) →
      Close (Int.ofNat i+1) Y (constant y) → ¬Same x y := by
  have ne {x y : Value} (D : (disp x y).v≠0) : ¬Same x y := by
    intro E
    apply D
    change y.v*x.d + -x.v*y.d=0
    change x.v*y.d=y.v*x.d at E
    rw [Int.neg_mul,E,Int.add_right_neg]
  obtain ⟨r,R|R⟩ := A
  · obtain ⟨n,N⟩ := (CompletedPoleParity0045.orientations (r:=r) CX CY).1 R
    exact ⟨n,fun x y X Y => ne (Int.ne_of_gt (N x y X Y))⟩
  · obtain ⟨n,N⟩ := (CompletedPoleParity0045.orientations (r:=r) CX CY).2 R
    exact ⟨n,fun x y X Y => ne (Int.ne_of_lt (N x y X Y))⟩

/-- Exact agreement with the literal divided-difference completion at
    every positively separated nearby completed input. The denominator
    guards on the deflated quotient and the eventual puncture are derived. -/
theorem agree (p q : Row) (l k : Nat) {a b : Value} {X Y : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (CX : Center a b X) (CY : Center a b Y)
    (A : IsolatedPoleGuard0035.Apart X Y)
    (G : TailAway (stock q k) a b X Y n) :
    Supply (evaluate a b (ExactDividedRead0045.divided p q l k) X Y) ∧
    Cauchy (evaluate a b (ExactDividedRead0045.divided p q l k) X Y) ∧
    Agree (evaluate a b (ExactDividedRead0045.divided p q l k) X Y)
      (evaluate a b (quotient (cross p q l k) (stock q k)) X Y) := by
  obtain ⟨R,C⟩ := SymbolicQuotientIncrement0040.candidateCompletion p q l k O CX CY N G
  obtain ⟨i,I⟩ := separated CX CY A
  obtain ⟨g,T⟩ := G
  have Z : NamedIncrementTransport0045.EventuallySame a b X Y
      (ExactDividedRead0045.divided p q l k) (quotient (cross p q l k) (stock q k)) := by
    refine ⟨max i g,fun j J x y WX WY XC YC => ?_⟩
    have Ij : i≤j := Nat.le_trans (Nat.le_max_left ..) J
    have Gj : g≤j := Nat.le_trans (Nat.le_max_right ..) J
    have E : Int.ofNat i+1≤Int.ofNat j+1 := Int.add_le_add_right (Int.ofNat_le.mpr Ij) _
    have D := I x y (clip (positive i) E XC) (clip (positive i) E YC)
    have W := T _ ⟨j,Gj,x,y,WX,WY,XC,YC,rfl⟩
    have NZ : (stock q k x y).v≠0 := by
      intro H
      have M := (SquarefreeGuardTransfer.away_mag N).mp W
      simp [H,SquarefreeGuardTransfer.mag] at M
      exact Int.not_le_of_gt (stock q k x y).pos M
    exact ExactDividedRead0045.exact p q l k x y
      (fun H => NZ (show (suffix q k x y).v*(suffix q k x x).v=0 from by rw [H,Int.zero_mul]))
      (fun H => NZ (show (suffix q k x y).v*(suffix q k x x).v=0 from by rw [H,Int.mul_zero])) D
  have L := NamedIncrementTransport0045.transport Z C
  exact ⟨NamedBivariatePolynomial0030.supply O CX CY,(NamedGraph.trans R L ⟨L.2,L.1⟩).1,L⟩

theorem limit (p q : Row) (l k : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (CX : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) (j : Int) (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y → IsolatedPoleGuard0035.Apart X Y →
      Supply (evaluate a b (ExactDividedRead0045.divided p q l k) X Y) ∧
      Cauchy (evaluate a b (ExactDividedRead0045.divided p q l k) X Y) ∧
      Close j (evaluate a b (ExactDividedRead0045.divided p q l k) X Y)
        (evaluate a b (quotient (cross p q l k) (stock q k)) X X) := by
  obtain ⟨s,S,H⟩ := GuardedNextCoefficient0040.stockGuard q k N O CX G
  have N2 := mulPos (positive 1) N
  have C := mulPos (mulPos (positive 1) N2) N2
  have J2 := mulPos (positive 1) J
  obtain ⟨u,U,F⟩ := GuardedNextCoefficient0040.continuous p q l k N O CX G (2*j) J2
  refine ⟨max s u,Int.lt_of_lt_of_le S (Int.le_max_left ..),fun Y CY NY AY => ?_⟩
  have T := H Y CY (clip S (Int.le_max_left ..) NY)
  obtain ⟨RS,RC,E⟩ := agree p q l k C O CX CY AY T
  obtain ⟨Q,_⟩ := SymbolicQuotientIncrement0040.candidateCompletion p q l k O CX CY C T
  exact ⟨RS,RC,NamedContinuity.join Q (NamedContinuity.close_of_agree E J2)
    (F Y CY (clip U (Int.le_max_right ..) NY))⟩

#print axioms limit
#print axioms separated
#print axioms agree
end CoefficientPole.CompletedLiteralSecant0045
