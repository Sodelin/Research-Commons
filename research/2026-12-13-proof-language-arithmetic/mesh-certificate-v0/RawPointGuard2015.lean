import RawNumeratorZero2005
import FastGuard1950
set_option autoImplicit false
namespace CoefficientPole.RawPointGuard
open ModulusZone (Value)
open MovingWindow (atom)
open MasonGeneralRationalABC (Row)
open MasonGuardRational (read)
open RawEndpointFirst (form exactRead)
open ExecutableRawDecision (Result Cert)
open AdjacentSplice (Same)
open RationalProgram (eval far need verify)

theorem zeroWidth {a b : Value} (H : Same a b) (m : Int) :
    ¬ RelationalTail.Sep m a b := by
  change a.v*b.d=b.v*a.d at H
  change ¬ a.d*b.d ≤ m*(b.v*a.d-a.v*b.d)
  rw [H,Int.sub_self,Int.mul_zero]
  exact Int.not_le.mpr (Int.mul_pos a.pos b.pos)

theorem sample {z : Value} (H : z.v ≠ 0) : far (2*z.d) z = true := by
  apply decide_eq_true
  have K := z.pos
  have N : 0 ≤ 2*z.d := Int.le_of_lt (Int.mul_pos (by decide) K)
  by_cases P : 0 < z.v
  · left
    simpa only [Int.mul_one] using
      (Int.mul_le_mul_of_nonneg_left (show 1 ≤ z.v by omega) N)
  · right
    simpa only [Int.mul_one] using
      (Int.mul_le_mul_of_nonneg_left (show 1 ≤ -z.v by omega) N)

def run (p : Row) (a b : Value) (H : Same a b) : {r : Result // Cert p a b r} :=
  if Z : (RawNumeratorZero.stock a.v a.d p.num).1=0 then
    ⟨.zero a,⟨SignedOrderCore.refl _,(by change a.v*b.d ≤ b.v*a.d; rw [show a.v*b.d=b.v*a.d from H]; exact Int.le_refl _)⟩,(RawNumeratorZero.fractionFree a).mp Z⟩
  else
    let y := eval (form p) a
    let k := 2*y.d
    have N : 0 < k := Int.mul_pos (by decide) y.pos
    have live : y.v ≠ 0 := fun h => Z ((RawNumeratorZero.fractionFree a).mpr
      ((MasonSupportZero.zeroRecode (exactRead p a)).mp h))
    let P := FastGuard.singleLeaf (MasonGuardPacket.coefficients p) k N
      (zeroWidth H (need a b (form p) k)) (sample live)
    ⟨.guard k P.mesh,P.checks⟩

def aliasTwo : Value := ⟨8,4,by decide⟩
def report (p : Row) : String :=
  let a := atom 2
  let b := aliasTwo
  match (run p a b (by rfl)).val with
  | .guard n s =>
    if verify a b s (.recip n (form p)) then "verified guard" else "invalid"
  | .zero x => "zero at " ++ toString x.v ++ "/" ++ toString x.d
  | .bracket _ _ => "bracket"

#eval report ⟨[4,-4,1],-7,by decide⟩
#eval report ⟨[5,-4,1],-7,by decide⟩
#print axioms zeroWidth
#print axioms sample
#print axioms run
end CoefficientPole.RawPointGuard
