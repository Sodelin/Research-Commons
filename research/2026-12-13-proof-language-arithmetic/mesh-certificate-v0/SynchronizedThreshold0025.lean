import SynchronizedByOrder0020
set_option autoImplicit false
namespace CoefficientPole.SynchronizedThreshold0025
open ModulusZone (Value)
open MovingWindow (Near atom)
open SquarefreeGuardTransfer (mag)
open RationalProgram (Away)
open MasonGeneralRationalABC (Row)
open RelationalTail (Supply Cauchy Late Family)
open NamedGraph (Agree constant)
open MetricChart (Close)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open MasonGuardRational (read)
open MasonGuardPacket (coefficients)
open FiniteHornerModulus (eval)
open SymbolicLeadingReceipt0000 (stockSlot)
open SymbolicResidual0015 (residual)
open NamedLeadingBivariate0010 (suffix)
local notation "M" => RealLinear.mul
local notation "L" => NamedLeadingBivariate0010.leading

/-- The threshold for the punctured sample is chosen before the sample.
    After fixing any such sample, all sufficiently fine center
    approximations give the desired normalized correction tolerance. -/
theorem threshold (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : WindowSlope.le a b)
    (H : RootAt q a b X) (K : OrderAt q a b X k)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n) (i : Nat) :
    ∃ m : Nat, ∀ y, InWindow y a b → Close (Int.ofNat m+1) X (constant y) →
      (read q y).v≠0 → ∃ t : Int, 0<t ∧
        ∀ x, InWindow x a b → Close t X (constant x) →
          NamedSynchronized0020.inputs a b X i x y ∧ NamedSynchronized0020.receipt p q k i x y ∧
          Near (Int.ofNat i+1) (NamedSynchronized0020.normalized p q k x y) (L p q k x y) := by
  obtain ⟨g,Guard⟩ := NamedLeadingBivariate0010.tailGuard q k N G O H.1
  obtain ⟨u,U,F⟩ := (FiniteQuotientModulus.horner (a:=a) (b:=b) (coefficients p)).bound
  let m := max i g
  refine ⟨m,fun y WY CY D => ?_⟩
  let j := Int.ofNat i+1
  let e := (j*u*(2*n))*(read q y).d
  have K2 : 0<2*n := Int.mul_pos (by decide) N
  have EP : 0<e := Int.mul_pos (Int.mul_pos (Int.mul_pos (positive i) U) K2) (read q y).pos
  obtain ⟨r,R⟩ := NamedResidualUniform0020.fixedYResidualNear q k (SymbolicShift0000.atNamedRoot q k K).1 e EP
  obtain ⟨s,S⟩ := NamedPoleRelative0020.threshold q H D (show (0:Int)<1 from positive 0)
  let l := max m (max r s)
  have lo : m≤l := Nat.le_max_left .. 
  have lr : r≤l := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have ls : s≤l := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  have clip {o p : Nat} (P : o≤p) {z : Value} (C : Close (Int.ofNat p+1) X (constant z)) :
     Close (Int.ofNat o+1) X (constant z) :=
    NamedContinuity.clip (positive o) (Int.add_le_add_right (Int.ofNat_le.mpr P) _) C
  refine ⟨Int.ofNat l+1,show 0<Int.ofNat l+1 from positive l,fun x WX CX => ?_⟩
  have B := Guard (suffix q k x y) ⟨m,Nat.le_max_right _ _,x,y,WX,WY,clip lo CX,CY,rfl⟩
  have BD := (SquarefreeGuardTransfer.away_mag K2).mp B
  have BN : (suffix q k x y).v ≠ 0 := by
    intro h
    simp [h,mag] at BD
    exact Int.not_le_of_gt (suffix q k x y).pos BD
  have E : e * mag (residual q k x y).v < (residual q k x y).d := by
    have A := R x y WX WY (clip lr CX)
    exact Int.lt_of_not_ge (fun h =>
      (MarginScaleTransfer.zero_near.mp ⟨A.2,A.1⟩) ((SquarefreeGuardTransfer.away_mag EP).mpr h))
  have DD : 1≤mag (read q y).v := Int.ofNat_le.mpr (Int.natAbs_pos.mpr D)
  have E' := Int.lt_of_lt_of_le E (by
    have W := Int.mul_le_mul_of_nonneg_right DD (Int.le_of_lt (residual q k x y).pos)
    simpa only [Int.one_mul] using W)
  have A : NamedSynchronized0020.receipt p q k i x y :=
    ⟨D,BN,ReciprocalCorrectionNear0020.sufficient (positive i) U K2
      (BoundedPoleError0000.boundMag (F y y WY WY)) B (by
        change e * mag (residual q k x y).v < _ at E'
        unfold e j at E'
        rwa [Int.mul_assoc _ (read q y).d, Int.mul_comm (read q y).d, ←Int.mul_assoc] at E')⟩
  exact ⟨⟨WX,WY,clip (Nat.le_trans (Nat.le_max_left ..) lo) CX,clip (Nat.le_max_left ..) CY,
    (S x WX (clip ls CX)).2⟩,A,SynchronizedRelative0020.receiptNear p q k i x y A⟩

#print axioms threshold
end CoefficientPole.SynchronizedThreshold0025
