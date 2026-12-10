import Std

namespace ProofBridge.EvenPentagon

theorem unmatchedAtMostSix (m C alpha tau d : Int)
    (hC : C=m-1) (ha : 0≤alpha) (ht : tau≤1)
    (hd : d=tau-alpha) (hsk : C≤2*d+3) : m≤6 := by omega

theorem nextEvenAfterFour (m k : Int) (hp : m=2*k) (h : m>4) : 6≤m := by omega

theorem fourConfiguration (alpha tau d plus minus : Int)
    (ha0 : 0≤alpha) (ha1 : alpha≤1)
    (ht0 : 0≤tau) (ht1 : tau≤1)
    (hd0 : 0≤d) (hd : d=tau-alpha) (hne : alpha≠tau)
    (hC : plus+minus+d=3) (hs : plus-minus=1-alpha-tau) :
    alpha=0 ∧ tau=1 ∧ d=1 ∧ plus=1 ∧ minus=1 := by omega

theorem pentagonDeficitMargin : (7*21 : Nat) > 9*11 := by decide
theorem pentagonClippingMargin : (1089*375 : Nat) > 509*800 := by decide
theorem pentagonCosineMargin : (5*125^2 : Nat) > 279^2 := by decide

end ProofBridge.EvenPentagon
