import RawCubicWindowFTC2030
import BernsteinCubicSigned2030
set_option autoImplicit false
namespace CoefficientPole.RawCubicSignedFTC
open ModulusZone (Value)
open BernsteinWindow (gap stock low high)
open BernsteinCubicWindow2030 (controls point_bound cube)
open BernsteinCubicSigned (neg)
open BernsteinRawCubic (row poly horner)
open RawCubicWindowFTC (factor)
open MasonGuardPacket (coefficients)
open MasonGuardRational (E read)
open MovingWindow (atom)

theorem controlsNeg (c l q r S A B : Int) :
    controls (-c) (-l) (-q) (-r) S A B = neg (controls c l q r S A B) := by
  unfold controls BernsteinCubicWindow2030.mixed cube BernsteinCubic2025.triple neg
  simp only [Int.neg_mul]
  congr 1 <;> first | omega | (congr 1 <;> first | omega | (congr 1 <;> omega))

theorem fromNegativeBound {c l q r D m k S : Int}
    (HD : 0<D) (SP : 0<S) (K0 : 0≤k) (K : S*D≤k*m)
    (x : Value) (W : m*x.d*x.d*x.d≤S*(-poly c l q r x.d x.v)) :
    (read (row c l q r D HD) x).d ≤ k*(-(read (row c l q r D HD) x).v) := by
  let A := x.d*x.d*x.d
  let F := -poly c l q r x.d x.v
  have PA : 0<A := Int.mul_pos (Int.mul_pos x.pos x.pos) x.pos
  have M : m*A≤S*F := by simpa only [A,F,Int.mul_assoc] using W
  have U := Int.mul_le_mul_of_nonneg_right K (Int.le_of_lt PA)
  have V := Int.mul_le_mul_of_nonneg_left M K0
  have T : (S*D)*A≤k*(S*F) := Int.le_trans U (by simpa only [Int.mul_assoc] using V)
  have G : (D*A)*S≤(k*F)*S := by
    have L : (D*A)*S=(S*D)*A := by ac_rfl
    have R : (k*F)*S=k*(S*F) := by ac_rfl
    rwa [L,R]
  have Z := Int.le_of_mul_le_mul_right G SP
  obtain ⟨EN,ED⟩ := horner x c l q r
  change (D*D)*(E x [c,l,q,r]).d ≤ k*(-(D*(E x [c,l,q,r]).v))
  rw [EN,ED]
  have L := Int.mul_le_mul_of_nonneg_right Z (Int.mul_nonneg (Int.le_of_lt HD) (Int.le_of_lt x.pos))
  simpa only [A,F,Int.mul_neg,Int.neg_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using L

theorem negative {a b : Value} {c l q r D m k : Int} (depth : Nat)
    (ab : 0<gap a b) (HD : 0<D) (K0 : 0<k) (K : factor a b*D≤k*m)
    (H : BernsteinCubic2025.run m (neg (controls c l q r (stock a b) (low a b) (high a b))) depth=true)
    (cs : List Value) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (coefficients (row c l q r D HD)))
      (QuotientPacket.slope cs (coefficients (row c l q r D HD))) a b := by
  have ab' : WindowSlope.le a b := by unfold gap at ab; unfold WindowSlope.le; omega
  have S : 0<stock a b := Int.mul_pos a.pos b.pos
  have P : 0<factor a b := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) S) S) S
  apply QuotientPacket.ordinary cs _ ab' K0
  intro x I
  have W := point_bound (c:= -c) (l:= -l) (q:= -q) (r:= -r) depth ab I (by rw [controlsNeg]; exact H)
  have Neg : cube (-c) (-l) (-q) (-r) x.d x.v = -poly c l q r x.d x.v := by
    simp only [cube,poly,Int.neg_mul]
    omega
  rw [Neg] at W
  exact SquarefreeGuardTransfer.same_away K0 (MasonGuardPacket.readPacket _ x).symm
    (.inr (fromNegativeBound HD P (Int.le_of_lt K0) K x W))

open RawCubicWindowFTC (start)
def fixture := controls (-65537) 458751 (-524288) (-1048576)
  (stock start (atom 1)) (low start (atom 1)) (high start (atom 1))
#eval (BernsteinCubic2025.run 768 (neg fixture) 8, BernsteinCubic2025.run 768 (neg fixture) 10)
theorem negativeFixture (cs : List Value) :
  let p := row (-65537) 458751 (-524288) (-1048576) 1048576 (by decide)
  GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (coefficients p))
    (QuotientPacket.slope cs (coefficients p)) start (atom 1) :=
  negative (D:=1048576) (m:=768) (k:=2097152) 10
    (by decide) (by decide) (by decide) (by decide) (by decide) cs

#print axioms controlsNeg
#print axioms fromNegativeBound
#print axioms negative
#print axioms negativeFixture
end CoefficientPole.RawCubicSignedFTC
