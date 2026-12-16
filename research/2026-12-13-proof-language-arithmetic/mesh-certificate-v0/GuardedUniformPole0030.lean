import SynchronizedTerminal0025
set_option autoImplicit false
namespace CoefficientPole.GuardedUniformPole0030
open ModulusZone (Value)
open MovingWindow (Near atom)
open SquarefreeGuardTransfer (mag)
open RationalProgram (Away)
open MasonGeneralRationalABC (Row)
open RelationalTail (Late Family lower_cutoff)
open NamedGraph (constant)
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
local notation "L" => NamedLeadingBivariate0010.leading
local notation "Raw" => ReducedCompletionAgreement2330.raw

theorem uniform (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : WindowSlope.le a b)
    (H : RootAt q a b X) (K : OrderAt q a b X k)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (j : Int) (J : 0<j) :
    ∃ m vStage : Nat, ∀ d : Int, 0<d → ∃ t : Int, 0<t ∧
      ∀ x y v, InWindow x a b → InWindow y a b → Close t X (constant x) →
        Close (Int.ofNat m+1) X (constant y) → Away d (read q y) →
        Late (Raw p (stockSlot q k) a b X) vStage v →
        Near j (NamedSynchronized0020.normalized p q k x y) v := by
  have P := mulPos (positive 1) J
  obtain ⟨_,_,A,B⟩ := NamedLeadingTail0015.completion p q k N G O H.1
    (Y:=NamedBridge0005.joint a b (L p q k) X) (fun _ _ e => e)
  obtain ⟨l,T⟩ := A (2*j) P
  obtain ⟨r,U⟩ := B (2*j) P
  obtain ⟨g,Guard⟩ := NamedLeadingBivariate0010.tailGuard q k N G O H.1
  obtain ⟨u,V,Bnd⟩ := (FiniteQuotientModulus.horner (a:=a) (b:=b) (coefficients p)).bound
  let m := max g (l+r)
  refine ⟨m,l+r,fun d D => ?_⟩
  have K2 : 0<2*n := mulPos (positive 1) N
  let e := ((2*j)*u*(2*n))*d
  have EP : 0<e := mulPos (mulPos (mulPos P V) K2) D
  obtain ⟨s,S⟩ := NamedResidualUniform0020.fixedYResidualNear q k (SymbolicShift0000.atNamedRoot q k K).1 e EP
  let h := max s m
  have Hs : s≤h := Nat.le_max_left ..
  have Hm : m≤h := Nat.le_max_right ..
  have clip {v w : Nat} (C : v≤w) {x : Value} (Q : Close (Int.ofNat w+1) X (constant x)) :
      Close (Int.ofNat v+1) X (constant x) :=
    NamedContinuity.clip (positive v) (Int.add_le_add_right (Int.ofNat_le.mpr C) _) Q
  refine ⟨Int.ofNat h+1,show 0<Int.ofNat h+1 from positive h,fun x y v WX WY CX CY DY VRaw => ?_⟩
  have GuardB := Guard _ ⟨m,Nat.le_max_left _ _,x,y,WX,WY,clip Hm CX,CY,rfl⟩
  have GuardB' := (SquarefreeGuardTransfer.away_mag K2).mp GuardB
  have BN : (suffix q k x y).v≠0 := by
    intro H; simp [H,mag] at GuardB'; exact Int.not_le_of_gt (suffix q k x y).pos GuardB'
  have GuardD := (SquarefreeGuardTransfer.away_mag D).mp DY
  have DN : (read q y).v≠0 := by
    intro H; simp [H,mag] at GuardD; exact Int.not_le_of_gt (read q y).pos GuardD
  have Small : e * mag (residual q k x y).v < (residual q k x y).d := by
    have A := S x y WX WY (clip Hs CX)
    exact Int.lt_of_not_ge (fun h =>
      (MarginScaleTransfer.zero_near.mp ⟨A.2,A.1⟩) ((SquarefreeGuardTransfer.away_mag EP).mpr h))
  have R : ((2*j)*u*(2*n))*mag (residual q k x y).v*(read q y).d <
      mag (read q y).v*(residual q k x y).d := by
    calc
      _ ≤ ((2*j)*u*(2*n))*mag (residual q k x y).v*(d*mag (read q y).v) :=
        Int.mul_le_mul_of_nonneg_left GuardD (Int.mul_nonneg
          (Int.le_of_lt (mulPos (mulPos P V) K2)) (Int.ofNat_zero_le _))
      _ = (e*mag (residual q k x y).v)*mag (read q y).v := by unfold e; ac_rfl
      _ < _ := by
        rw [Int.mul_comm (mag (read q y).v)]
        exact Int.mul_lt_mul_of_pos_right Small (Int.ofNat_lt.mpr (Int.natAbs_pos.mpr DN))
  have NR : Near (2*j) (NamedSynchronized0020.normalized p q k x y) (L p q k x y) :=
    ReciprocalCorrectionNear0020.near P (SymbolicResidual0015.crossCorrection p q k x y DN BN)
      (ReciprocalCorrectionNear0020.sufficient P V K2 (BoundedPoleError0000.boundMag (Bnd y y WY WY)) GuardB R)
  have W : Late (NamedBridge0005.joint a b (L p q k) X) (l+r) (L p q k x y) :=
    ⟨m,Nat.le_max_right ..,x,y,WX,WY,clip Hm CX,CY,rfl⟩
  have il : l ≤ l+r := Nat.le_add_right _ _
  have ir : r ≤ l+r := Nat.le_add_left _ _
  have C : Near (2*j) (L p q k x y) v :=
    ⟨U _ _ (lower_cutoff ir VRaw) (lower_cutoff ir W),T _ _ (lower_cutoff il W) (lower_cutoff il VRaw)⟩
  exact TubeAtlas.near_join NR C
#print axioms uniform
end CoefficientPole.GuardedUniformPole0030
