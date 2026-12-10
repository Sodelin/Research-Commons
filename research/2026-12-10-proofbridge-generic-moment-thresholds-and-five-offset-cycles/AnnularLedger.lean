import Lean
namespace AnnularLedger

theorem parallelogram_profile (a b w p0 pa pb pD : Int)
    (hm : p0 + pa + pb + pD = 0)
    (ha : pa+pD = w*b) (hb : pb+pD = -(w*a)) :
    p0 = w*(a-b)+pD ∧ pa = w*b-pD ∧ pb = -(w*a)-pD := by
  rw [Int.mul_sub]
  omega

theorem double_charge (m a t k : Nat)
    (ha : m ≤ 1+2*a) (ht : m ≤ 1+2*t) (hbudget : a+t ≤ k) :
    2*((m)/2) ≤ k := by omega

theorem windingTwoThree (m a t k : Nat)
    (hm : 2 ≤ m) (ha : m ≤ 1+2*a) (ht : m ≤ 1+2*t)
    (hbudget : a+t ≤ k) : 2 ≤ k := by
  omega

#print axioms parallelogram_profile
#print axioms double_charge
end AnnularLedger
