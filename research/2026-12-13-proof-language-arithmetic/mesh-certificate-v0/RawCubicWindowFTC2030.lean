import BernsteinRawCubic2030
import BernsteinCubicWindow2030
set_option autoImplicit false
namespace CoefficientPole.RawCubicWindowFTC
open ModulusZone (Value)
open BernsteinWindow (gap stock low high)
open BernsteinCubicWindow2030 (controls point_bound)
open BernsteinRawCubic (row fromBound)
open MasonGuardPacket (coefficients)
open MovingWindow (atom)

def factor (a b : Value) : Int := 3*stock a b*stock a b*stock a b

theorem ordinary {a b : Value} {c l q r D m k : Int} (depth : Nat)
    (ab : 0<gap a b) (HD : 0<D) (K0 : 0<k) (K : factor a b*D≤k*m)
    (H : BernsteinCubic2025.run m (controls c l q r (stock a b) (low a b) (high a b)) depth=true)
    (cs : List Value) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (coefficients (row c l q r D HD)))
      (QuotientPacket.slope cs (coefficients (row c l q r D HD))) a b := by
  have ab' : WindowSlope.le a b := by unfold gap at ab; unfold WindowSlope.le; omega
  have S : 0<stock a b := Int.mul_pos a.pos b.pos
  have P : 0<factor a b := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) S) S) S
  apply QuotientPacket.ordinary cs _ ab' K0
  intro x I
  have W := fromBound HD P (Int.le_of_lt K0) K x (point_bound depth ab I H)
  exact SquarefreeGuardTransfer.same_away K0 (MasonGuardPacket.readPacket _ x).symm W

def start : Value := ⟨-1,8,by decide⟩
def test (n : Nat) : Bool :=
    BernsteinCubic2025.run 768 (controls 65537 (-458751) 524288 1048576
      (stock start (atom 1)) (low start (atom 1)) (high start (atom 1))) n
#eval (test 4,test 8,test 10,test 12)
theorem fixture (cs : List Value) :
  let p := row 65537 (-458751) 524288 1048576 1048576 (by decide)
  GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (coefficients p))
    (QuotientPacket.slope cs (coefficients p)) start (atom 1) :=
  ordinary (D:=1048576) (m:=768) (k:=2097152) 10
    (by decide) (by decide) (by decide) (by decide) (by decide) cs

#print axioms ordinary
#print axioms fixture
end CoefficientPole.RawCubicWindowFTC
