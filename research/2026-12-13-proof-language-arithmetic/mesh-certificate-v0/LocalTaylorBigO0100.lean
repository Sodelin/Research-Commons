import TaylorRemainderLimit0100
import EscapingNoCompletion2335
set_option autoImplicit false
namespace CoefficientPole.LocalTaylorBigO0100
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open NamedContinuity (Center)
open MetricChart (Close)
open SymbolicLeadingReceipt0000 (stockSlot)
open CompletedTaylorRemainder0055 (remainderName)

theorem uniform (p q : Row) (l k j : Nat) {a b : Value} {X : Family} {n : Int}
    (N : 0<n) (O : WindowSlope.le a b) (H : Center a b X)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) :
    ∃ m B : Int, 0<m ∧ 0<B ∧ ∀ Y, Center a b Y → Close m X Y →
      ∃ i : Nat, ∀ r, RelationalTail.Late (remainderName p q l k j a b X Y) i r →
        SquarefreeGuardTransfer.mag r.v ≤ B*r.d := by
  obtain ⟨m,M,T⟩ := TaylorRemainderLimit0100.tends p q l k j N O H G 1 (by decide)
  obtain ⟨S,C⟩ := ControlledQuotientJets0050.completed p q l k j N O H G
  obtain ⟨B,b,CB⟩ := EscapingNoCompletion2335.cauchyBound S C
  have B0 : 0≤B := by
    obtain ⟨z,Z⟩ := S b
    apply Int.le_of_mul_le_mul_right _ z.pos
    rw [Int.zero_mul]
    exact Int.le_trans (Int.ofNat_zero_le z.v.natAbs) (CB z Z)
  refine ⟨m,B+1,M,by omega,fun Y HY CY => ?_⟩
  obtain ⟨_,_,i,I⟩ := T Y HY CY
  obtain ⟨v,V⟩ := S (max b i)
  refine ⟨i,fun r R => ?_⟩
  have VC := CB v (RelationalTail.lower_cutoff (Nat.le_max_left ..) V)
  have L := I r v R (RelationalTail.lower_cutoff (Nat.le_max_right ..) V)
  -- Compare magnitudes after cancellation of rational stocks; the
  -- fixed bound B was obtained before choosing the moving endpoint.
  have p := Int.lt_of_not_ge L.1
  have q := Int.lt_of_not_ge L.2
  unfold RelationalTail.Sep at p q
  simp only [Int.one_mul] at p q
  have Vp : v.v ≤ B*v.d := Int.le_trans Int.le_natAbs VC
  have Vn : -v.v ≤ B*v.d := by
    have E : -v.v ≤ SquarefreeGuardTransfer.mag (-v.v) := Int.le_natAbs
    unfold SquarefreeGuardTransfer.mag at E
    rw [Int.natAbs_neg] at E
    exact Int.le_trans E VC
  have Vpp := Int.mul_le_mul_of_nonneg_right Vp (Int.le_of_lt r.pos)
  have Vnn := Int.mul_le_mul_of_nonneg_right Vn (Int.le_of_lt r.pos)
  rw [Int.neg_mul] at Vnn
  have W : (B+1)*r.d*v.d = (B*v.d)*r.d + r.d*v.d := by
    rw [Int.add_mul, Int.add_mul,Int.one_mul]
    congr 1 <;> ac_rfl
  rw [Int.mul_comm v.d r.d] at q
  apply Int.le_of_mul_le_mul_right _ v.pos
  rw [W]
  rcases Int.natAbs_eq r.v with A|A
  · change r.v=SquarefreeGuardTransfer.mag r.v at A
    rw [←A]
    omega
  · change r.v = -SquarefreeGuardTransfer.mag r.v at A
    have E := congrArg Int.neg A
    change -r.v = -(-SquarefreeGuardTransfer.mag r.v) at E
    rw [Int.neg_neg] at E
    rw [←E,Int.neg_mul]
    omega

#print axioms uniform
end CoefficientPole.LocalTaylorBigO0100
