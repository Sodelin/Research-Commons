import Std

namespace ProofBridge.RegularProfile

theorem oddTail (p k e sc : Int)
    (hn : 2*p+1 ≤ sc)
    (hs : sc ≤ 2*p+2*e-k)
    (hk0 : 0 ≤ k) (hk2 : k ≤ 2)
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hek : e ≤ k) :
    k = 1 ∧ e = 1 := by omega

theorem evenInnerTail (p k e sc : Int)
    (hn : 2*p ≤ sc)
    (hs : sc ≤ 2*p-2+2*e-k)
    (hk2 : k ≤ 2) (hek : e ≤ k) :
    k = 2 ∧ e = 2 := by omega

theorem evenOuterTail (p k sc : Int)
    (hn : 2*p ≤ sc) (hs : sc ≤ 2*p-k) (hk0 : 0 ≤ k) :
    k = 0 := by omega

end ProofBridge.RegularProfile
