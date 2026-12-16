import QuotientDerivativeError0200
import DifferentiatedJetCertificate0200
import ResidualDerivativeMass0200
set_option autoImplicit false
namespace CoefficientPole.NormalizedResidualBound0200
open ModulusZone (Value)
open RationalResidualGrowth0110 (Mass nonneg)
open HigherQuotientRemainder0050 (head residual)
open FiniteIntervalBounds (Bounded bounded_mul)
open RationalProgram (Away inv)
open OrientedCut (neg)
open RationalShiftFactor0000 (power)
open DifferentiatedJetCertificate0200 (rs rsD)

private theorem reflect {x : Value} {M : Int} (B : Bounded M x) : Bounded M (neg x) := by
  obtain ⟨L,U⟩ := B
  change -M*x.d≤x.v*1 at L
  change x.v*1≤M*x.d at U
  change -M*x.d≤-x.v*1 ∧ -x.v*1≤M*x.d
  simp only [Int.mul_one,Int.neg_mul] at *
  exact ⟨Int.neg_le_neg U,by simpa only [Int.neg_neg] using Int.neg_le_neg L⟩

private theorem recode {x y : Value} {d : Int} (J : AdjacentSplice.Same x y)
    (H : Bounded d x) : Bounded d y :=
  ⟨Spike.Stack.transV H.1 (show WindowSlope.le x y by unfold WindowSlope.le; rw [J]; exact Int.le_refl _),Spike.Stack.transV (show WindowSlope.le y x by unfold WindowSlope.le; rw [J]; exact Int.le_refl _) H.2⟩

theorem powerAway (v : Value) {s : Int} (P : 0<s) (G : Away s v) (j : Nat) :
    Away (s^j) (power v j) := by
  have E : SquarefreeGuardTransfer.power v j=power v j := by
    induction j with
    | zero => rfl
    | succ j I => exact congrArg (RealLinear.mul v) I
  have S (j : Nat) : SquarefreeGuardTransfer.scalePower s j=s^j := by
    induction j with
    | zero => rfl
    | succ j I =>
      change s*SquarefreeGuardTransfer.scalePower s j=s^(j+1)
      rw [I,Int.pow_succ,Int.mul_comm]
  have T := (SquarefreeGuardTransfer.power_guard P G j).2
  rwa [E,S j] at T

/-- Divide both value and derivative residuals by the same guarded
    fixed stock power. The derivative only pays the fixed input degree. -/
theorem bounds (B A : List Value) {s N L : Int} (S : 0<s)
    (G : Away s (head B)) (NB : Mass B N) (LA : Mass A L)
    (h : Value) (H : Bounded 1 h) (j : Nat) :
    Bounded (L*(N*s)^j) (neg (rs B A h j)) ∧
      Bounded ((Int.ofNat (max (A.length-1) (B.length-1))*L)*(N*s)^j) (neg (rsD B A h j)) := by
  have SP : 0<s^j := Int.pow_pos S
  have VA := RationalProgram.inv_box SP (powerAway (head B) S G j)
  have M0 : 0≤N^j*L := Int.mul_nonneg (Int.pow_nonneg (nonneg NB)) (nonneg LA)
  have P := reflect (bounded_mul M0 (Int.le_of_lt SP) (RationalResidualGrowth0110.readGrowth NB LA j H) VA)
  have Q := reflect (bounded_mul (Int.mul_nonneg (Int.ofNat_zero_le _) M0) (Int.le_of_lt SP)
    (ResidualDerivativeMass0200.residualDerivative NB LA j H) VA)
  have pow (i : Nat) : (N*s)^i=N^i*s^i := by
    induction i with
    | zero => rfl
    | succ i I => rw [Int.pow_succ,I,Int.pow_succ N,Int.pow_succ s]; ac_rfl
  have EQ : AdjacentSplice.Same (neg (RealLinear.mul
      (FiniteHornerModulus.eval h (FiniteHornerDerivative.derivative (residual B j A)))
      (inv (power (head B) j)))) (neg (rsD B A h j)) := by
    have G := CubicTiltFTC.prod (FiniteHornerDerivative.diagonal h (residual B j A)).symm
      (show AdjacentSplice.Same (inv (power (head B) j)) (inv (power (head B) j)) from rfl)
    change AdjacentSplice.Same (neg _) (neg (RealLinear.mul (FiniteHornerSecant.secant h h (residual B j A)) _))
    unfold AdjacentSplice.Same OrientedCut.neg at *
    dsimp only at *
    rw [Int.neg_mul,Int.neg_mul,G]
  rw [pow]
  exact ⟨(show (N^j*L)*s^j=L*(N^j*s^j) by ac_rfl) ▸ P,
    (show (Int.ofNat (max (A.length-1) (B.length-1))*(N^j*L))*s^j=
       (Int.ofNat (max (A.length-1) (B.length-1))*L)*(N^j*s^j) by ac_rfl) ▸ recode EQ Q⟩

#print axioms bounds
end CoefficientPole.NormalizedResidualBound0200
