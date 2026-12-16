import IntegerTaylorDecay0100
import BoundedPoleError0000
set_option autoImplicit false
namespace CoefficientPole.IntegerTaylorAuto0105
open ModulusZone (Value)
open FiniteSingularPart0000 (head)
open IntegerResidualGrowth0100 (norm)
open MovingWindow (Near)
open MasonGuardRational (E)
open SquarefreeGuardTransfer (mag)
open FiniteIntervalBounds (Bounded)
open RationalProgram (Away inv)
open IntegerTaylorDecay0100 (approx)

def inside (B : List Int) (h : Value) := 2*(Int.ofNat (norm B)+1)*mag h.v≤h.d

theorem automatic (B : List Int) (h : Value) (B0 : head B≠0) (H : inside B h) :
    Away 2 (E h B) ∧ Bounded 1 h ∧ 2*Int.ofNat (norm B)*mag h.v≤h.d := by
  unfold inside at H
  have small (n : Int) (N : n≤2*(Int.ofNat (norm B)+1)) : n*mag h.v≤h.d :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right N (Int.ofNat_zero_le _)) H
  have U : Bounded 1 h := by
    have X := small 1 (by have I : 0 ≤ Int.ofNat (norm B) := Int.ofNat_zero_le _; omega)
    apply RationalProgram.box.mpr
    simp only [Int.one_mul, mag] at X ⊢
    have N := Int.le_natAbs (a := -h.v)
    rw [Int.natAbs_neg] at N
    have Q : -h.v ≤ h.d := Int.le_trans N X
    exact ⟨by omega, Int.le_trans Int.le_natAbs X⟩
  refine ⟨?_, U, small _ (by omega)⟩
  cases B with
  | nil => exact False.elim (B0 rfl)
  | cons c cs =>
    change c ≠ 0 at B0
    have S := small (2*Int.ofNat (norm cs)) (by rw [norm, Int.ofNat_eq_coe, Int.ofNat_eq_coe, Int.natCast_add]; omega)
    let t := E h cs
    have T : mag t.v ≤ Int.ofNat (norm cs)*t.d :=
      BoundedPoleError0000.boundMag (IntegerResidualGrowth0100.onUnit cs h U)
    have W : 2*mag (h.v*t.v)≤h.d*t.d := by
      rw [ScaledPowerBound0100.magMul, ←Int.mul_assoc]
      apply Int.le_trans (Int.mul_le_mul_of_nonneg_left T (Int.mul_nonneg (by decide) (Int.ofNat_zero_le _)))
      simpa only [mag,Int.ofNat_eq_coe,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using
        Int.mul_le_mul_of_nonneg_right S (Int.le_of_lt t.pos)
    have V : h.v*t.v≤mag (h.v*t.v) := Int.le_natAbs
    have Z := Int.le_natAbs (a := -(h.v*t.v))
    rw [Int.natAbs_neg] at Z
    change -(h.v*t.v) ≤ mag (h.v*t.v) at Z
    change h.d*t.d*1 ≤ 2*(h.v*t.v*1+c*(h.d*t.d)) ∨ h.d*t.d*1 ≤ 2*(-(h.v*t.v*1+c*(h.d*t.d)))
    simp only [Int.mul_one]
    have P := Int.le_of_lt (Int.mul_pos h.pos t.pos)
    rcases (show 1≤c ∨ c≤ -1 by omega) with L|L
    · have A := Int.mul_le_mul_of_nonneg_right L P
      rw [Int.one_mul] at A
      omega
    · have A := Int.mul_le_mul_of_nonneg_right L P
      rw [Int.neg_mul,Int.one_mul] at A
      omega

#print axioms automatic

/-- One precision witness works at every rational displacement in this box. -/
theorem uniform (B A : List Int) (B0 : head B≠0) (j : Int) (J : 0<j) :
    ∃ n : Nat, ∀ m, n≤m → ∀ h : Value, inside B h →
      Near j (approx B A m h) (RealLinear.mul (E h A) (inv (E h B))) := by
  let L := 2*Int.ofNat (norm A)
  have P : 0<L+1 := Int.add_pos_of_nonneg_of_pos (Int.mul_nonneg (by decide) (Int.ofNat_zero_le _)) (by decide)
  obtain ⟨n,T⟩ := GeometricNames0100.eventualScale J P
  refine ⟨n,fun m ML h H => GeometricNames0100.closePair J (T m ML) ?_⟩
  obtain ⟨G,U,S⟩ := automatic B h B0 H
  have D := IntegerTaylorDecay0100.error B A h m B0 (by decide : (0:Int)<2) G U S
  exact Int.le_trans D (Int.mul_le_mul_of_nonneg_right (by omega : L≤L+1)
    (Int.le_of_lt (Int.mul_pos (approx B A m h).pos (RealLinear.mul (E h A) (inv (E h B))).pos)))

#print axioms uniform
end CoefficientPole.IntegerTaylorAuto0105
