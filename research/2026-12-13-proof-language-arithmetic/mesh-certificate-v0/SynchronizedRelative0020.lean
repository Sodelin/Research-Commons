import NamedSynchronized0020
import ReciprocalCorrectionNear0020
import NamedPoleRelative0020
import BoundedPoleError0000
set_option autoImplicit false
namespace CoefficientPole.SynchronizedRelative0020
open ModulusZone (Value)
open MovingWindow (Near atom)
open SquarefreeGuardTransfer (mag)
open RationalProgram (Away)
open MasonGeneralRationalABC (Row)
open RelationalTail (Supply Cauchy Late)
open NamedGraph (Agree constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open SignedOrderCore (positive weak)
open NamedRootUniquenessInterface2225 (RootAt)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients)
open FiniteHornerModulus (eval)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicResidual0015 (residual)
open NamedLeadingBivariate0010 (suffix)
local notation "M" => RealLinear.mul
local notation "L" => NamedLeadingBivariate0010.leading
variable {a b : Value} {X : RelationalTail.Family}

theorem receiptNear (p q : Row) (k i : Nat) (x y : Value)
    (R : NamedSynchronized0020.receipt p q k i x y) :
    Near (Int.ofNat i+1) (NamedSynchronized0020.normalized p q k x y) (L p q k x y) :=
  NamedSynchronized0020.nearOfReceipt
    (fun _ _ _ _ _ H _ J Q => ReciprocalCorrectionNear0020.near J H Q) p q k i x y R

def FixedResidual (q : Row) (k : Nat) (a b : Value) (X : RelationalTail.Family) : Prop :=
  ∀ y, InWindow y a b → ∀ e : Int, 0<e → ∃ t : Int, 0<t ∧
    ∀ x, InWindow x a b → Close t X (constant x) → Near e (residual q k x y) (atom 0)

theorem completion (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (O : CutAudit.lt a b) (H : RootAt q a b X)
    (Q : IntegerPseudoEuclid.Live q.num) (R : FixedResidual q k a b X) :
    Supply (NamedSynchronized0020.family p q k a b X) ∧ Cauchy (NamedSynchronized0020.family p q k a b X) ∧
      Agree (NamedSynchronized0020.family p q k a b X) (ReducedCompletionAgreement2330.raw p (stockSlot q k) a b X) := by
  refine NamedSynchronized0020.completion p q k N G (weak O) H.1 (receiptNear p q k) ?_
  intro i
  obtain ⟨g,G'⟩ := NamedLeadingBivariate0010.tailGuard q k N G (weak O) H.1
  let m := max i g
  obtain ⟨y,WY,CY,D,S⟩ := NamedPoleRelative0020.pairSupply q Q O H m
  have cn (s : Nat) (T : s≤m) (z : Value) (C : Close (Int.ofNat m+1) X (constant z)) :
      Close (Int.ofNat s+1) X (constant z) :=
    NamedContinuity.clip (positive s) (Int.add_le_add_right (Int.ofNat_le.mpr T) _) C
  obtain ⟨u,U,F⟩ := (FiniteQuotientModulus.horner (a:=a) (b:=b) (coefficients p)).bound
  let j := Int.ofNat i+1
  let e := (j*u*(2*n))*(read q y).d
  have K : 0<2*n := Int.mul_pos (by decide) N
  have EP : 0<e := Int.mul_pos (Int.mul_pos (Int.mul_pos (positive i) U) K) (read q y).pos
  obtain ⟨t,T,R⟩ := R y WY e EP
  obtain ⟨x,WX,CX,CT,_,V⟩ := S 1 t (positive 0) T
  have B := G' (suffix q k x y)
    ⟨m,Nat.le_max_right _ _,x,y,WX,WY,CX,CY,rfl⟩
  have BD := (SquarefreeGuardTransfer.away_mag K).mp B
  have BN : (suffix q k x y).v ≠ 0 := by
    intro h
    simp [h,mag] at BD
    exact Int.not_le_of_gt (suffix q k x y).pos BD
  have E : e * mag (residual q k x y).v < (residual q k x y).d := by
    have A := R x WX CT
    exact Int.lt_of_not_ge (fun h =>
      (MarginScaleTransfer.zero_near.mp ⟨A.2,A.1⟩) ((SquarefreeGuardTransfer.away_mag EP).mpr h))
  have DD : 1≤mag (read q y).v := Int.ofNat_le.mpr (Int.natAbs_pos.mpr D)
  have E' := Int.lt_of_lt_of_le E (by
    have W := Int.mul_le_mul_of_nonneg_right DD (Int.le_of_lt (residual q k x y).pos)
    simpa only [Int.one_mul] using W)
  exact ⟨x,y,⟨WX,WY,cn i (Nat.le_max_left ..) x CX,cn i (Nat.le_max_left ..) y CY,V⟩,
    D,BN,ReciprocalCorrectionNear0020.sufficient (positive i) U K
      (BoundedPoleError0000.boundMag (F y y WY WY)) B (by
        change e * mag (residual q k x y).v < _ at E'
        unfold e j at E'
        rwa [Int.mul_assoc _ (read q y).d, Int.mul_comm (read q y).d, ←Int.mul_assoc] at E')⟩

#print axioms completion
end CoefficientPole.SynchronizedRelative0020
