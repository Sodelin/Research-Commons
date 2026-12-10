import Std

namespace ProofBridge.AxialAndOdd

theorem oddSaturationCounts (m k crossings ca ct : Int)
    (hk : k = m-1) (hc : m-1 ≤ crossings)
    (ha : crossings ≤ 2*ca) (ht : crossings ≤ 2*ct)
    (hs : ca+ct ≤ k) :
    crossings = m-1 ∧ 2*ca = m-1 ∧ 2*ct = m-1 := by
  omega

theorem strictIntegerLift (n oldBound : Int)
    (h₁ : oldBound ≤ n) (h₂ : n ≠ oldBound) : oldBound+1 ≤ n := by
  omega

-- The rational margin after bounding pi above by 22/7 and squaring.
theorem capMargin :
    (225*484*1000^6 : Nat) < 64*49*677*323^5*125^2 := by
  decide

theorem capMarginExact :
    (64*49*677*323^5*125^2 : Nat) - 225*484*1000^6 =
      7726531652945839000000 := by
  decide

end ProofBridge.AxialAndOdd
