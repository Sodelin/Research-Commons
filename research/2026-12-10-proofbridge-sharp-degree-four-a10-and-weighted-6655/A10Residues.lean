import Std

namespace ProofBridge.A10

def tailSlack (r : Nat) : Nat :=
  #[0,31,14,45,28,59,42,25,56,39,22,53,36,67,50,33,
    16,47,30,61,44,27,10,41,24,55,38,21,52,35,18,49,
    32,15,46,29,12,43,26,57,40,23,6,37,20,51,34,17][(r+47)%48]!

def exceptional (r : Nat) : Bool :=
  #[6,9,12,14,15,20,26,29,32,40,46].contains (r%48)

def baseSlack (r : Nat) : Nat := (65+48-(593*r)%48)%48

theorem residueTable : ∀ r : Fin 48,
    tailSlack r.val = baseSlack r.val + (if exceptional r.val then 48 else 0) := by decide

theorem slopeCoprime : Nat.gcd 593 48 = 1 := by decide

theorem driftNumerator (m : Int) :
    593*(m+48)-65 = (593*m-65)+48*593 := by omega

theorem repairCoordinates (m A D T x y z : Int)
    (hx : 48*x = m - D + 2*A + T)
    (hy : 2*y = 16*x - A - T)
    (hz : 2*z = 34*x - 3*A - T) :
    A - 9*x - y + z = 0 ∧ D + 23*x + y + z = m ∧
    T - 7*x + 3*y - z = 0 := by omega

end ProofBridge.A10
