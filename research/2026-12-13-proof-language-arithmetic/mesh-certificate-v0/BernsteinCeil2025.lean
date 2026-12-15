import BernsteinSignedWindow2020
set_option autoImplicit false
namespace CoefficientPole.BernsteinCeil
open ModulusZone (Value)
open BernsteinWindow (controls stock low high gap)
open BernsteinSigned2015 (neg)
open BernsteinRawQuadratic (row)
open MovingWindow (atom)

def least (target m : Int) : Int := (target-1)/m+1

theorem least_iff {t m k : Int} (M : 0 < m) :
    least t m ≤ k ↔ t ≤ k*m := by
  unfold least
  constructor
  · intro H
    have Q := (Int.ediv_lt_iff_lt_mul M).mp (show (t-1)/m < k by omega)
    omega
  · intro H
    have Q := (Int.ediv_lt_iff_lt_mul M).mpr (show t-1 < k*m by omega)
    omega

theorem least_pos {t m : Int} (T : 0<t) (M : 0<m) : 0<least t m := by
  have H := Int.ediv_nonneg (show 0≤t-1 by omega) (Int.le_of_lt M)
  unfold least
  omega

def target (a b : Value) (D : Int) : Int := (2*stock a b*stock a b)*D
def budget (a b : Value) (D m : Int) : Int := least (target a b D) m

theorem budget_pos {a b : Value} {D m : Int} (HD : 0<D) (M : 0<m) :
    0<budget a b D m :=
  least_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) (Int.mul_pos a.pos b.pos))
    (Int.mul_pos a.pos b.pos)) HD) M

theorem budget_covers {a b : Value} {D m : Int} (M : 0<m) :
    target a b D ≤ budget a b D m*m :=
  (least_iff M).mp (Int.le_refl _)

theorem auto {a b : Value} {c l q D m : Int} (depth : Nat)
    (ab : 0<gap a b) (HD : 0<D) (M : 0<m)
    (H : BernsteinRecursive2010.run m (controls c l q (stock a b) (low a b) (high a b)) depth=true ∨
      BernsteinRecursive2010.run m (neg (controls c l q (stock a b) (low a b) (high a b))) depth=true)
    (cs : List Value) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (MasonGuardPacket.coefficients (row c l q D HD)))
      (QuotientPacket.slope cs (MasonGuardPacket.coefficients (row c l q D HD))) a b := by
  rcases H with P|N
  · exact BernsteinWindow.ordinary depth ab HD (budget_pos HD M) (budget_covers M) P cs
  · exact BernsteinSignedWindow.negativeOrdinary depth ab HD (budget_pos HD M) M (budget_covers M) N cs

#eval (least 25 4,least 24 4)
#eval budget (atom (-2)) (atom 3) 1048576 2
#print axioms least_iff
#print axioms budget_pos
#print axioms auto
end CoefficientPole.BernsteinCeil
namespace CoefficientPole.BernsteinCeil
theorem scale_invariant {t m g : Int} (M : 0<m) (G : 0<g) :
    least (g*t) (g*m) = least t m := by
  have GM := Int.mul_pos G M
  have P := (least_iff M).mp (Int.le_refl (least t m))
  have Q := (least_iff GM).mp (Int.le_refl (least (g*t) (g*m)))
  apply Int.le_antisymm
  · apply (least_iff GM).mpr
    have T := Int.mul_le_mul_of_nonneg_left P (Int.le_of_lt G)
    simpa only [Int.mul_assoc,Int.mul_left_comm] using T
  · apply (least_iff M).mpr
    apply Int.le_of_mul_le_mul_left _ G
    simpa only [Int.mul_assoc,Int.mul_left_comm] using Q
#print axioms scale_invariant
end CoefficientPole.BernsteinCeil
