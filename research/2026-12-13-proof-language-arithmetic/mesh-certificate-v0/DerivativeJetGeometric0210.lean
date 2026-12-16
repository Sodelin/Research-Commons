import NormalizedResidualBound0200
import HornerQuotientSecant0200
import BoundedPoleError0000
import GeometricErrorCongruence0210
set_option autoImplicit false
namespace CoefficientPole.DerivativeJetGeometric0210
open ModulusZone (Value)
open FiniteHornerModulus (eval)
open FiniteHornerDerivative (derivative)
open FiniteHornerDerivativeRules0200 (D readsDerivative)
open TaylorJetDerivative0150 (coefficientwise derivativeJet)
open HigherQuotientRemainder0050 (head)
open RationalJetPrefix0055 (jet)
open RationalResidualGrowth0110 (Mass nonneg onUnit)
open FiniteIntervalBounds (Bounded)
open SquarefreeGuardTransfer (mag)
open RationalProgram (Away inv)
open EndpointMotion (add)
open OrientedCut (neg)
open CubicTiltFTC (prod)
open AdjacentSplice (Same same_trans)
open GaugeReplay (carryAdd)
open GeometricNames0100 (Error)
local notation "M" => RealLinear.mul

def budget (N L s k : Int) (al bl : Nat) : Int :=
  (N*(L*(N*s)+(Int.ofNat (max (al-1) (bl-1))*L)*(N*s)) +
    (Int.ofNat (bl-1)*N)*(L*(N*s)))*(k*k)

private theorem boundRecode {x y : Value} {N : Int} (E : Same x y) (H : Bounded N x) :
    Bounded N y :=
  ⟨Spike.Stack.transV H.1 (show WindowSlope.le x y by unfold WindowSlope.le; rw [E]; exact Int.le_refl _),
    Spike.Stack.transV (show WindowSlope.le y x by unfold WindowSlope.le; rw [E]; exact Int.le_refl _) H.2⟩

/-- A single guarded rational sample. The constant is independent of
    truncation order and displacement; only coefficient lengths and budgets enter. -/
theorem bound (B A : List Value) {s k N L : Int} (S : 0<s) (K : 0<k)
    (G : Away s (head B)) (P : Mass B N) (Q : Mass A L) (h : Value)
    (H : Bounded 1 h) (J : Away k (eval h B)) (HC : 4*(N*s)*mag h.v≤h.d) (m : Nat) :
    Error m (budget N L s k A.length B.length)
      (eval h (derivativeJet B A m)) (HornerQuotientSecant0200.deriv A B h) := by
  let C := N*s
  let E := L*C
  let T := (Int.ofNat (max (A.length-1) (B.length-1))*L)*C
  let DB := Int.ofNat (B.length-1)*N
  let R := neg (DifferentiatedJetCertificate0200.rs B A h (m+1))
  let RD := neg (DifferentiatedJetCertificate0200.rsD B A h (m+1))
  have C0 : 0≤C := Int.mul_nonneg (nonneg P) (Int.le_of_lt S)
  have E0 : 0≤E := Int.mul_nonneg (nonneg Q) C0
  have T0 : 0≤T := Int.mul_nonneg (Int.mul_nonneg (Int.ofNat_zero_le _) (nonneg Q)) C0
  have D0 : 0≤DB := Int.mul_nonneg (Int.ofNat_zero_le _) (nonneg P)
  obtain ⟨RR,RD'⟩ := NormalizedResidualBound0200.bounds B A S G P Q h H (m+1)
  have X : L*C^(m+1)=E*C^m := by rw [Int.pow_succ]; unfold E; ac_rfl
  have Y : (Int.ofNat (max (A.length-1) (B.length-1))*L)*C^(m+1)=T*C^m := by
    rw [Int.pow_succ]; unfold T; ac_rfl
  change Bounded (L*C^(m+1)) R at RR
  change Bounded ((Int.ofNat (max (A.length-1) (B.length-1))*L)*C^(m+1)) RD at RD'
  rw [X] at RR
  rw [Y] at RD'
  have Bd : Bounded DB (D h B) :=
    boundRecode (readsDerivative h B).symm (ResidualDerivativeMass0200.derivativeRead P H)
  have W := QuotientDerivativeError0200.residualBudget (eval h B) (D h B) h R RD m
    C0 (nonneg P) D0 E0 T0 (onUnit P H) Bd H RR RD'
  let F := N*(E+T)+DB*E
  have F0 : 0≤F := Int.add_nonneg (Int.mul_nonneg (nonneg P) (Int.add_nonneg E0 T0)) (Int.mul_nonneg D0 E0)
  have U := QuotientDerivativeError0200.geometric _ _ _ _ h m (Int.mul_pos K K)
    (SquarefreeGuardTransfer.away_product K K J J) C0 F0 W HC
    (DifferentiatedJetCertificate0200.clearedDerivativeError B A h m
      (fun Z => (Int.not_le_of_gt (head B).pos) (by
        have W := (SquarefreeGuardTransfer.away_mag S).mp G
        rwa [Z,show mag 0=0 from rfl,Int.mul_zero] at W)))
  refine GeometricErrorCongruence0210.congr U ?_ (HornerQuotientSecant0200.diagonal A B h) (Int.le_refl _)
  exact same_trans (readsDerivative ..)
    (by rw [coefficientwise]; rfl)

#print axioms bound
theorem budgetNonneg {N L s k : Int} (N0 : 0≤N) (L0 : 0≤L) (S : 0≤s) (K : 0≤k)
    (al bl : Nat) : 0≤budget N L s k al bl := by
  have C0 := Int.mul_nonneg N0 S
  exact Int.mul_nonneg (Int.add_nonneg
    (Int.mul_nonneg N0 (Int.add_nonneg (Int.mul_nonneg L0 C0)
      (Int.mul_nonneg (Int.mul_nonneg (Int.ofNat_zero_le _) L0) C0)))
    (Int.mul_nonneg (Int.mul_nonneg (Int.ofNat_zero_le _) N0) (Int.mul_nonneg L0 C0)))
    (Int.mul_nonneg K K)

theorem budgetMonotone {N L s k : Int} (N0 : 0≤N) (L0 : 0≤L) (S : 0≤s) (K : 0≤k)
    {al bl A B : Nat} (HA : al≤A) (HB : bl≤B) :
    budget N L s k al bl ≤ budget N L s k A B := by
  have C0 := Int.mul_nonneg N0 S
  have T : Int.ofNat (max (al-1) (bl-1)) ≤ Int.ofNat (max (A-1) (B-1)) :=
    Int.ofNat_le.mpr (by omega)
  have U : Int.ofNat (bl-1)≤ Int.ofNat (B-1) :=
    Int.ofNat_le.mpr (Nat.sub_le_sub_right HB _)
  unfold budget
  apply Int.mul_le_mul_of_nonneg_right _ (Int.mul_nonneg K K)
  exact Int.add_le_add
    (Int.mul_le_mul_of_nonneg_left
      (Int.add_le_add_left
        (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right T L0) C0) _) N0)
    (Int.mul_le_mul_of_nonneg_right (Int.mul_le_mul_of_nonneg_right U N0) (Int.mul_nonneg L0 C0))

theorem boundWithDegrees (B A : List Value) {s k N L : Int} (S : 0<s) (K : 0<k)
    (G : Away s (head B)) (P : Mass B N) (Q : Mass A L) (h : Value)
    (H : Bounded 1 h) (J : Away k (eval h B)) (HC : 4*(N*s)*mag h.v≤h.d) (m : Nat)
    {al bl : Nat} (HA : A.length≤al) (HB : B.length≤bl) :
    Error m (budget N L s k al bl)
      (eval h (derivativeJet B A m)) (HornerQuotientSecant0200.deriv A B h) := by
  have E := bound B A S K G P Q h H J HC m
  have W := budgetMonotone (nonneg P) (nonneg Q) (Int.le_of_lt S) (Int.le_of_lt K) HA HB
  exact Int.le_trans E (Int.mul_le_mul_of_nonneg_right W
    (Int.le_of_lt (Int.mul_pos (eval h (derivativeJet B A m)).pos (HornerQuotientSecant0200.deriv A B h).pos)))

#print axioms budgetNonneg
#print axioms budgetMonotone
#print axioms boundWithDegrees
end CoefficientPole.DerivativeJetGeometric0210
