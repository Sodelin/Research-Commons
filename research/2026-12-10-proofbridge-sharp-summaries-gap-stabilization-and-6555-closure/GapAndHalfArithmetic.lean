import Std

namespace ProofBridge.GapCutoff

-- Numerical consequences only: the safe-cut counting and geometric splice are separate.
theorem twoCutoffs (m k a : Int) (hk0 : 0≤k)
    (hk : k≤2*(m-1)) (ha : 7*m-6≤a) :
    4*k-m+2≤a ∧ 2*k-m+1<a := by omega

theorem upperAtFixedWind (a m : Int) :
    a+1+(a+3)*(m-1) = (a+1)*m + 2*(m-1) := by
  simp only [Int.mul_sub, Int.add_mul, Int.mul_one]
  omega

theorem windingFourBase : 4*(4:Int)-4+2=14 := by decide

theorem polygonHalfCap (n : Nat) (h : 4≤n) :
    (n+1)/2+2≤n := by omega

end ProofBridge.GapCutoff
