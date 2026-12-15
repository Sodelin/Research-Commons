import RawCubicSignedFTC2035
set_option autoImplicit false
namespace CoefficientPole.CubicAutoBudget
open ModulusZone (Value)
open BernsteinWindow (gap stock low high)
open BernsteinCubicWindow2030 (controls)
open BernsteinCubicSigned (neg)
open BernsteinRawCubic (row)
open RawCubicWindowFTC (factor)
open MasonGuardPacket (coefficients)
open MovingWindow (atom)

def budget (a b : Value) (D m : Int) := BernsteinCeil.least (factor a b*D) m

theorem auto {a b : Value} {c l q r D m : Int} (depth : Nat)
    (A : 0<gap a b) (Dpos : 0<D) (M : 0<m)
    (T : BernsteinCubic2025.run m (controls c l q r (stock a b) (low a b) (high a b)) depth=true ∨
      BernsteinCubic2025.run m (neg (controls c l q r (stock a b) (low a b) (high a b))) depth=true)
    (cs : List Value) :
    GaugeOrdinary.Conclusion (QuotientPacket.primitive cs (coefficients (row c l q r D Dpos)))
      (QuotientPacket.slope cs (coefficients (row c l q r D Dpos))) a b := by
  have S : 0<stock a b := Int.mul_pos a.pos b.pos
  have F : 0<factor a b := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) S) S) S
  have P : 0<budget a b D m := BernsteinCeil.least_pos (Int.mul_pos F Dpos) M
  have K : factor a b*D≤budget a b D m*m := (BernsteinCeil.least_iff M).mp (Int.le_refl _)
  rcases T with H|H
  · exact RawCubicWindowFTC.ordinary depth A Dpos P K H cs
  · exact RawCubicSignedFTC.negative depth A Dpos P K H cs

#eval budget RawCubicWindowFTC.start (atom 1) 1048576 768
#print axioms auto
end CoefficientPole.CubicAutoBudget
