import BernsteinDepthBudget2130
set_option autoImplicit false
namespace CoefficientPole.BernsteinBinaryBudget2135

/-- The least natural exponent n such that t < 2^n, even for a signed target. -/
def exponent (t : Int) : Nat :=
  if 0 < t then t.toNat.log2 + 1 else 0

theorem exponent_iff (t : Int) (n : Nat) :
    exponent t ≤ n ↔ t < (2 : Int)^n := by
  unfold exponent
  split
  · next P =>
    have T : (t.toNat : Int) = t := Int.toNat_of_nonneg (Int.le_of_lt P)
    have N : t.toNat ≠ 0 := by omega
    have E := Nat.log2_lt (n := t.toNat) (k := n) N
    change t.toNat.log2 + 1 ≤ n ↔ t < (2 : Int)^n
    have A : t.toNat.log2 + 1 ≤ n ↔ t.toNat.log2 < n := Iff.rfl
    rw [A, E]
    have C : ((t.toNat : Int) < (2 : Int)^n) ↔ t.toNat < 2^n := by
      change (Int.ofNat t.toNat < ((2 : Nat) : Int)^n) ↔ t.toNat < 2^n
      rw [← Int.natCast_pow 2 n]
      exact Int.ofNat_lt
    constructor
    · intro h
      have H := C.mpr h
      rw [T] at H
      exact H
    · intro h
      exact C.mp (T.symm ▸ h)
  · next P =>
    exact ⟨fun _ => Int.lt_of_le_of_lt (Int.le_of_not_gt P) (Int.pow_pos (by decide)),
      fun _ => Nat.zero_le _⟩

def depth (d : Nat) (D q m : Int) : Nat :=
  exponent (((d : Int)*D*q)/m)

theorem depth_iff (d : Nat) (D q m : Int) (M : 0 < m) (n : Nat) :
    depth d D q m ≤ n ↔ (d : Int)*D*q < m*(2 : Int)^n := by
  unfold depth
  rw [exponent_iff, Int.ediv_lt_iff_lt_mul M, Int.mul_comm ((2 : Int)^n) m]

theorem depth_pass (d : Nat) (D q m : Int) (M : 0 < m) :
    (d : Int)*D*q < m*(2 : Int)^(depth d D q m) :=
  (depth_iff d D q m M _).mp (Nat.le_refl _)

theorem exponent_eq_scan (t : Int) :
    exponent t = BernsteinDepthBudget2130.search t t.natAbs := by
  have C : t < (2 : Int)^t.natAbs := by
    have H := BernsteinDepthBudget2130.pow_ge t.natAbs
    have L : t ≤ (t.natAbs : Int) := Int.le_natAbs
    omega
  have A := (exponent_iff t _).mpr C
  apply Nat.le_antisymm
  · exact (exponent_iff t _).mpr (BernsteinDepthBudget2130.search_pass _ C)
  · exact BernsteinDepthBudget2130.search_least _ _ A
      ((exponent_iff t _).mp (Nat.le_refl _))

theorem depth_eq_scan (d : Nat) (D q m : Int) :
    depth d D q m = BernsteinDepthBudget2130.depth d D q m :=
  exponent_eq_scan (((d : Int)*D*q)/m)

#print axioms depth_eq_scan
#print axioms exponent_iff
#print axioms depth_iff
#print axioms depth_pass
end CoefficientPole.BernsteinBinaryBudget2135
