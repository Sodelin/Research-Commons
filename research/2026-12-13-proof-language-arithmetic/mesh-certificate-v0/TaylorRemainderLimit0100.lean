import CompletedTaylorRemainder0055
set_option autoImplicit false
namespace CoefficientPole.TaylorRemainderLimit0100
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open MovingWindow (atom)
open FiniteHornerModulus (eval)
open HigherQuotientRemainder0050 (head slots residual coefficient)
open ControlledQuotientJets0050 (denominatorHead)
open NamedLeadingBivariate0010 (suffix)
open RationalShiftFactor0000 (power)
open SymbolicResidual0015 (disp)
open SignedOrderCore PairArithmetic
open NamedBivariatePolynomial0030 (evaluate)
open RelationalTail (Family Supply Cauchy Late)
open NamedContinuity (Center clip)
open NamedGraph (Agree)
open AdjacentSplice (Same same_trans)
open NamedBivariateGuard0030 (quotient)
open HigherStockGuard0050 (denominator)
open CompletedTaylorCleared0055 (rem remControl)
open CompletedTaylorRemainder0055 (remainderName)
open CubicTiltFTC (prod)
open SymbolicLeadingReceipt0000 (stockSlot)
open MetricChart (Close)
local notation "M" => RealLinear.mul

def coefficientName (p q : Row) (l k j : Nat) (a b : Value) (X : Family) : Family :=
  evaluate a b (fun x _ => coefficient (slots q k x) (slots p l x) j) X X

private theorem powerEq (a : Value) (j : Nat) :
    SquarefreeGuardTransfer.power a j = power a j := by
  induction j with
  | zero => rfl
  | succ n ih => exact congrArg (M a) ih

private theorem samePower {a b : Value} (H : Same a b) (j : Nat) : Same (power a j) (power b j) := by
  induction j with
  | zero => rfl
  | succ n ih => exact prod H ih

theorem diagonalSample (p q : Row) (l k j : Nat) (x : Value) :
    Same (quotient (rem p q l k j) (denominator q k 1 j) x x) (coefficient (slots q k x) (slots p l x) j) := by
  have Z : (disp x x).v = 0 := by
    simp only [disp,EndpointMotion.add,AdjacentSplice.plus,OrientedCut.neg]
    rw [Int.neg_mul,Int.add_right_neg]
  have H (xs : List Value) : Same (eval (disp x x) xs) (head xs) := by
    cases xs with
    | nil => rfl
    | cons c cs =>
      simp [eval,head,Same,EndpointMotion.add,AdjacentSplice.plus,RealLinear.mul,Z,
        Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have D : Same (denominator q k 1 j x x) (power (head (slots q k x)) (j+1)) :=
    same_trans (by simp [denominator,powerEq,power,Same,RealLinear.mul,atom])
      (samePower (denominatorHead q k x).symm (j+1))
  exact prod (H _) (WindowPacket.inv_same D)

theorem diagonal (p q : Row) (l k j : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    Agree (remainderName p q l k j a b X X) (coefficientName p q l k j a b X) := by
  obtain ⟨m,MP,R⟩ := HigherStockGuard0050.complete q k 1 j N O H (remControl p q l k j) G
  obtain ⟨S,C⟩ := R X H (NamedContinuity.close_of_agree ⟨H.2.1,H.2.1⟩ MP)
  obtain ⟨T,D⟩ := ControlledQuotientJets0050.completed p q l k j N O H G
  apply (RelationalTail.same_iff S T C D).mpr (JoinAudit.exact_enough S T C D ?_)
  intro i
  obtain ⟨x,Wx,Ux,Cx⟩ := NamedContinuity.approximate O H (positive i)
  exact ⟨_,_,⟨i,Nat.le_refl _,x,x,⟨Wx,Ux⟩,⟨Wx,Ux⟩,Cx,Cx,rfl⟩,
    ⟨i,Nat.le_refl _,x,x,⟨Wx,Ux⟩,⟨Wx,Ux⟩,Cx,Cx,rfl⟩,diagonalSample p q l k j x⟩

/-- The remainder *after dividing off the formal h^j factor*, as already
    constructed by the guarded algebra, tends to the j-th coefficient.
    This statement does not invert the displacement. -/
theorem tends (p q : Row) (l k j : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) (e : Int) (E : 0<e) :
    ∃ m : Int, 0<m ∧ ∀ Y, Center a b Y → Close m X Y →
      Supply (remainderName p q l k j a b X Y) ∧ Cauchy (remainderName p q l k j a b X Y) ∧
      Close e (remainderName p q l k j a b X Y) (coefficientName p q l k j a b X) := by
  have E2 := mulPos (positive 1) E
  obtain ⟨m,MP,C⟩ := HigherStockGuard0050.continuous q k 1 j N O H (remControl p q l k j) G (2*e) E2
  obtain ⟨t,T,R⟩ := HigherStockGuard0050.complete q k 1 j N O H (remControl p q l k j) G
  have S := NamedBivariatePolynomial0030.supply O H H
    (F:=quotient (rem p q l k j) (denominator q k 1 j))
  have B := NamedContinuity.close_of_agree (diagonal p q l k j N O H G) E2
  refine ⟨max m t,Int.lt_of_lt_of_le MP (Int.le_max_left ..),fun Y HY A => ?_⟩
  obtain ⟨YS,YC⟩ := R Y HY (clip T (Int.le_max_right ..) A)
  exact ⟨YS,YC,NamedContinuity.join S (C Y HY (clip MP (Int.le_max_left ..) A)) B⟩

#print axioms diagonalSample
#print axioms diagonal
#print axioms tends
end CoefficientPole.TaylorRemainderLimit0100
