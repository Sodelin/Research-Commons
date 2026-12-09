import Lean

/-!
Source-only proposal: no fresh Lean kernel receipt in this research pass.
This states a finite modular lemma, not a prime-frequency theorem.
-/

namespace ProofBridge.Digits.CVUnit

theorem relativeUnitGuard (m a c d u v k : Int)
    (hu : u * c + v * d = 1 + k * m)
    (hc : m ∣ a * c) (hd : m ∣ a * d) : m ∣ a := by
  obtain ⟨x, hx⟩ := hc
  obtain ⟨y, hy⟩ := hd
  have hl : a * (u * c + v * d) = u * (a * c) + v * (a * d) := by
    rw [Int.mul_add]
    congr 1 <;> ac_rfl
  have hr : a * (u * c + v * d) = a + m * (a * k) := by
    rw [hu, Int.mul_add, Int.mul_one]
    congr 1 <;> ac_rfl
  have hs : u * (a * c) + v * (a * d) = m * (u * x) + m * (v * y) := by
    rw [hx, hy]
    congr 1 <;> ac_rfl
  refine ⟨u * x + v * y - a * k, ?_⟩
  rw [Int.mul_sub, Int.mul_add]
  omega

example (a : Int) (hc : (5 : Int) ∣ a * 2) (hd : (5 : Int) ∣ a * 4) :
    (5 : Int) ∣ a := relativeUnitGuard 5 a 2 4 0 4 3 (by decide) hc hd

example : ((6 : Int) ∣ 3 * 2) ∧ ((6 : Int) ∣ 3 * 4) ∧ ¬ (6 : Int) ∣ 3 := by decide

end ProofBridge.Digits.CVUnit
