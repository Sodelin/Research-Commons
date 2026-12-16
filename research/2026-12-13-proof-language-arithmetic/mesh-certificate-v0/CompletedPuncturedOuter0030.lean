import GuardedUniformPole0030
import NamedBivariateGuard0030
set_option autoImplicit false
namespace CoefficientPole.CompletedPuncturedOuter0030
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Late Family lower_cutoff Supply Cauchy)
open NamedGraph (constant)
open NamedContinuity (Center)
open MetricChart (Close)
open WindowOscillation (InWindow)
open SignedOrderCore PairArithmetic
open NamedRootUniquenessInterface2225 (RootAt)
open IntrinsicRootOrder2320 (OrderAt)
open MasonGuardRational (read)
open SymbolicLeadingReceipt0000 (stockSlot)
open RationalProgram (Away)
open NamedBivariatePolynomial0030 (evaluate)

def SampleAway (q : Row) (a b : Value) (Y : Family) : Prop :=
  ∃ d : Int, 0<d ∧ ∃ r : Nat, ∀ y, InWindow y a b →
    Close (Int.ofNat r+1) Y (constant y) → Away d (read q y)

/-- The approaching endpoint may itself be a completed name with no
    specified rational representative. The pole guard must hold locally at
    that endpoint; no uniform bound is claimed as Y approaches the root. -/
theorem outer (p q : Row) (k : Nat) {n : Int} (N : 0<n)
    {a b : Value} {X : Family} (O : WindowSlope.le a b)
    (H : RootAt q a b X) (K : OrderAt q a b X k)
    (G : BernsteinLocalMargin2140.NamedAway (stockSlot q k) a b n)
    (j : Int) (J : 0<j) :
    ∃ m : Int, 0<m ∧ ∀ Y : Family, Center a b Y → Close m X Y → SampleAway q a b Y →
      Supply (evaluate a b (NamedSynchronized0020.normalized p q k) X Y) ∧
      Close j (evaluate a b (NamedSynchronized0020.normalized p q k) X Y)
        (ReducedCompletionAgreement2330.raw p (stockSlot q k) a b X) := by
  obtain ⟨m,vStage,T⟩ := GuardedUniformPole0030.uniform p q k N O H K G j J
  have P : 0<Int.ofNat m+1 := positive m
  have D := mulPos (positive 1) P
  refine ⟨2*(Int.ofNat m+1),D,fun Y HY C A => ⟨NamedBivariatePolynomial0030.supply O H.1 HY,?_⟩⟩
  obtain ⟨d,DP,r,R⟩ := A
  obtain ⟨t,TP,U⟩ := T d DP
  obtain ⟨s,E⟩ := oneRep TP
  change t=Int.ofNat s+1 at E
  obtain ⟨g,F⟩ := oneRep D
  change 2*(Int.ofNat m+1)=Int.ofNat g+1 at F
  let l := max (max r s) (max g vStage)
  have lr : r≤l := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have ls : s≤l := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have lg : g≤l := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
  have lv : vStage≤l := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)
  refine ⟨l,?_⟩
  rintro _ v ⟨i,I,x,y,WX,WY,CX,CY,rfl⟩ V
  have leCast {z : Nat} (Z : z≤l) : Int.ofNat z+1≤Int.ofNat i+1 :=
     Int.add_le_add_right (Int.ofNat_le.mpr (Nat.le_trans Z I)) _
  have X' : Close t X (constant x) := NamedContinuity.clip TP (by rw [E]; exact leCast ls) CX
  have Y' : Close (2*(Int.ofNat m+1)) Y (constant y) :=
    NamedContinuity.clip D (by rw [F]; exact leCast lg) CY
  have Y'' := NamedContinuity.join HY.1 C Y'
  have B := R y WY (NamedContinuity.clip (positive r) (leCast lr) CY)
  exact U x y v WX WY X' Y'' B (lower_cutoff lv V)
#print axioms outer
end CoefficientPole.CompletedPuncturedOuter0030
