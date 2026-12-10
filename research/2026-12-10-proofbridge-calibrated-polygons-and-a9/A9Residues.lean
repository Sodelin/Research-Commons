import Std

namespace ProofBridge.A9

def sigma (r : Nat) : Nat :=
  #[5,0,9,4,13,8,17,12,21,16,11,6,15,10,19,14,9,4,13,8,17,
    12,7,16,11,6,15,10,5,14,9,4,13,8,17,12,7,2,11,6,15,10][r % 42]!

def exceptional (r : Nat) : Bool :=
  #[6,8,9,12,14,15,20,23,26,29,34,40].contains (r % 42)

def baseSlack (r : Nat) : Nat := (19 + 14 - (159*r) % 14) % 14

theorem residueTable : ∀ r : Fin 42,
    sigma r.val = baseSlack r.val + (if exceptional r.val then 14 else 0) := by
  decide

theorem uniqueZero : ∀ r : Fin 42, sigma r.val = 0 ↔ r.val = 1 := by
  decide

theorem driftNumerator (m : Int) : 159 * (m + 42) - 19 =
    (159 * m - 19) + 14 * 477 := by omega

theorem repairCoordinates (m A D T x y z : Int)
    (hx : 42*x = m - D + 2*A + T)
    (hy : 2*y = 14*x - A - T)
    (hz : 2*z = 30*x - 3*A - T) :
    A - 8*x - y + z = 0 ∧ D + 20*x + y + z = m ∧
    T - 6*x + 3*y - z = 0 := by omega

end ProofBridge.A9
