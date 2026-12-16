import DerivativeSeriesChart0155
import LaurentTwoMargin0125
set_option autoImplicit false
namespace CoefficientPole.DerivativeChartGuards0210
open ModulusZone (Value)
open MasonGeneralRationalABC (Row)
open RelationalTail (Family)
open WindowOscillation (InWindow)
open DerivativeSeriesChart0155 (Chart)
open RationalResidualGrowth0110 (Mass nonneg onUnit)
open HigherQuotientRemainder0050 (head slots)
open RationalProgram (Away)
open FiniteIntervalBounds (Bounded)
open FiniteHornerModulus (eval)
open SymbolicResidual0015 (disp)
open SquarefreeGuardTransfer (mag)
open MovingWindow (atom)
open EndpointMotion (add)
local notation "M" => RealLinear.mul

private theorem nz {s : Int} {v : Value} (A : Away s v) : v.v≠0 := by
  intro Z
  have P := v.pos
  rcases A with A|A <;> simp only [Z,Int.neg_zero,Int.mul_zero] at A <;> omega

private theorem boxOfMag {v : Value} {n : Int} (H : mag v.v≤n*v.d) : Bounded n v := by
  have A := Int.le_natAbs (a:=v.v)
  have B := Int.le_natAbs (a:= -v.v)
  rw [Int.natAbs_neg] at B
  change v.v≤mag v.v at A
  change -v.v≤mag v.v at B
  have C := Int.neg_le_neg (Int.le_trans B H)
  rw [Int.neg_neg] at C
  exact RationalProgram.box.mpr ⟨C,Int.le_trans A H⟩

theorem positiveMass {B : List Value} {N s : Int} (P : Mass B N)
    (A : Away s (head B)) : 0<N := by
  have X := nz A
  cases P with
  | nil => exact (X rfl).elim
  | @cons b bs c m C T U =>
    have Z : 0<c := by
      by_cases F : c=0
      · subst c
        obtain ⟨l,r⟩ := RationalProgram.box.mp T
        simp only [Int.zero_mul,Int.neg_zero] at l r
        exact (X (Int.le_antisymm r l)).elim
      · omega
    exact Int.lt_of_lt_of_le Z (Int.le_add_of_nonneg_right (nonneg U))

theorem unit {B : List Value} {N s : Int} (S : 0<s) (P : Mass B N)
    (A : Away s (head B)) (h : Value) (C : 4*(N*s)*mag h.v≤h.d) : Bounded 1 h := by
  have N0 := positiveMass P A
  have E := Int.mul_pos (by decide : (0:Int)<4) (Int.mul_pos N0 S)
  have J : (1:Int)≤4*(N*s) := E
  have W := Int.mul_le_mul_of_nonneg_right J (Int.ofNat_zero_le h.v.natAbs)
  change 1*mag h.v≤4*(N*s)*mag h.v at W
  rw [Int.one_mul] at W
  apply boxOfMag
  rw [Int.one_mul]
  exact Int.le_trans W C

/-- The evaluated denominator is already guarded on the quarter chart:
    the Horner tail consumes at most one quarter of the original head
    margin. No second contraction or continuity estimate is needed. -/
theorem evaluated {B : List Value} {N s : Int} (S : 0<s) (P : Mass B N)
    (A : Away s (head B)) (h : Value) (C : 4*(N*s)*mag h.v≤h.d) :
    Away (2*s) (eval h B) := by
  have H := unit S P A h C
  have X := nz A
  cases P with
  | nil => exact (X rfl).elim
  | @cons b bs c m HC HB T =>
    let u := eval h bs
    let e := M h u
    have M0 := nonneg T
    have K := BoundedPoleError0000.boundMag (onUnit T H)
    have L : mag u.v≤(c+m)*u.d := Int.le_trans K
      (Int.mul_le_mul_of_nonneg_right (Int.le_add_of_nonneg_left HC) (Int.le_of_lt u.pos))
    have W : (2*s)*mag h.v*mag u.v≤h.d*u.d := by
      have P : 0≤(2*s)*mag h.v := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (by decide) S))
        (Int.ofNat_zero_le _)
      have Q : (2:Int)*((c+m)*s)≤4*((c+m)*s) := Int.mul_le_mul_of_nonneg_right (by decide)
        (Int.mul_nonneg (Int.add_nonneg HC M0) (Int.le_of_lt S))
      have R := Int.le_trans (Int.mul_le_mul_of_nonneg_right Q (Int.ofNat_zero_le h.v.natAbs)) C
      calc
        _ ≤ (2*s)*mag h.v*((c+m)*u.d) := Int.mul_le_mul_of_nonneg_left L P
        _ = (2*((c+m)*s)*mag h.v)*u.d := by ac_rfl
        _ ≤ h.d*u.d := Int.mul_le_mul_of_nonneg_right R (Int.le_of_lt u.pos)
    have B : Bounded 1 (M (atom (2*s)) e) := by
      apply boxOfMag
      change mag ((2*s)*(h.v*u.v))≤1*(1*(h.d*u.d))
      rw [Int.one_mul,Int.one_mul,ScaledPowerBound0100.magMul (2*s) (h.v*u.v),ScaledPowerBound0100.magMul h.v u.v,
        show mag (2*s)=2*s from Int.natAbs_of_nonneg (Int.le_of_lt (Int.mul_pos (by decide) S))]
      simpa only [Int.mul_assoc] using W
    change Away (2*s) (add e b)
    exact LaurentTwoMargin0125.spend A B

theorem fromChart (p q : Row) (l k : Nat) {a b : Value} {X : Family} {s P N : Int}
    (H : Chart p q l k a b X s P N) :
    ∀ x y, InWindow x a b → InWindow y a b →
      Bounded 1 (disp x y) ∧ Away (2*(2*s)) (eval (disp x y) (slots q k x)) := by
  obtain ⟨_,S,_,_,_,T⟩ := H
  have S2 := Int.mul_pos (by decide : (0:Int)<2) S
  intro x y WX WY
  obtain ⟨A,_,B,C⟩ := T x y WX WY
  exact ⟨unit S2 A B _ C,evaluated S2 A B _ C⟩

#print axioms positiveMass
#print axioms unit
#print axioms evaluated
#print axioms fromChart
end CoefficientPole.DerivativeChartGuards0210
