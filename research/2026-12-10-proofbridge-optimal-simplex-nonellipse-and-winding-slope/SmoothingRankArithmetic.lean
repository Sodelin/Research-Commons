import Std
namespace ProofBridge
/-- Doubled units encode the potentially half-integral unmatched cancellation
counts. This checks the numerical implication, not the geometric rank input. -/
theorem smoothing_rank_scaled (C x y g z sa2 st2 M2 cT2 tp tm : Int)
    (_hx : 0 ≤ x) (_hy : 0 ≤ y) (hg : g ≤ y)
    (ha : 0 ≤ sa2) (_ht : 0 ≤ st2) (hs : sa2 + st2 ≤ 2*x)
    (hm : M2 ≤ 2*x + sa2 + st2 + 2*y - 2*g)
    (hz : z ≤ y - g)
    (_htp : 0 ≤ tp) (htm : 0 ≤ tm) (hsplit : tp + tm = st2)
    (hc : cT2 = C + st2)
    (hbudget : cT2 ≤ 2*M2 + 12*g + sa2 - st2 + 4*tp + 2*tm - 2 + 2*z) :
    C ≤ 12*x + 12*y - 2 := by omega

/-- Since the cancellation count is integral, the last inequality is rounded
up. For natural m, (m+12)/12 equals ceil((m+1)/12). -/
theorem winding_cancel_ceil (m k C x y : Nat)
    (hy : C + 1 = m + y)
    (hx : k = C + x)
    (h : C + 2 ≤ 12*x + 12*y) :
    m + (m + 12) / 12 ≤ k + 1 := by omega

/-- N is rows; (a+1)*m accounts for net positive mass in the profile.
This is the arithmetic layer after the hand smoothing argument. -/
theorem winding_rows_ceil (a m N k C x y : Nat)
    (hrows : N = (a + 1)*m + k)
    (hy : C + 1 = m + y)
    (hx : k = C + x)
    (h : C + 2 ≤ 12*x + 12*y) :
    (a + 2)*m + (m + 12) / 12 ≤ N + 1 := by
  have hc := winding_cancel_ceil m k C x y hy hx h
  have hd : (a + 2)*m = (a+1)*m + m := by
    rw [show a+2 = (a+1)+1 by omega, Nat.add_mul, Nat.one_mul]
  omega
end ProofBridge
