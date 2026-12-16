import SymbolicQuotientIncrement0040
set_option autoImplicit false
namespace CoefficientPole.NamedNextCoefficient0040
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family Late Supply Cauchy lower_cutoff)
open NamedContinuity (Center)
open NamedBivariatePolynomial0030 (evaluate)
open SymbolicQuotientIncrement0040 (cross stock candidateCompletion)
open NamedLeadingBivariate0010 (suffix tailGuard)
open RationalProgram (Away)
open SymbolicLeadingReceipt0000 (stockSlot)
open NamedBivariateGuard0030 (quotient)

theorem diagonalStockGuard (q : Row) (k : Nat) {a b : Value} {X : Family}
    (O : WindowSlope.le a b) (H : Center a b X) {n : Int} (N : 0<n)
    (A : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    NamedBivariateQuotientCongr0035.TailAway (stock q k) a b X X ((2*n)*(2*n)) := by
  obtain ⟨i,I⟩ := tailGuard q k N A O H
  have P : 0<2*n := SignedOrderCore.mulPos (SignedOrderCore.positive 1) N
  refine ⟨i,?_⟩
  rintro _ ⟨j,J,x,y,Wx,Wy,Cx,Cy,rfl⟩
  exact SquarefreeGuardTransfer.away_product P P
    (I (suffix q k x y) ⟨j,J,x,y,Wx,Wy,Cx,Cy,rfl⟩)
    (I (suffix q k x x) ⟨j,J,x,x,Wx,Wx,Cx,Cx,rfl⟩)

theorem completedNext (p q : Row) (l k : Nat) {a b : Value} {X : Family}
    (O : WindowSlope.le a b) (H : Center a b X) {n : Int} (N : 0<n)
    (A : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    let C := evaluate a b (quotient (cross p q l k) (stock q k)) X X
    Supply C ∧ Cauchy C := by
  have P : 0<2*n := SignedOrderCore.mulPos (SignedOrderCore.positive 1) N
  exact candidateCompletion p q l k O H H (SignedOrderCore.mulPos P P)
    (diagonalStockGuard q k O H N A)

#print axioms diagonalStockGuard
#print axioms completedNext
end CoefficientPole.NamedNextCoefficient0040
