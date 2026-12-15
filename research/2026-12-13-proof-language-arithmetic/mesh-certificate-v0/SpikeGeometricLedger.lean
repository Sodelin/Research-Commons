import SpikeDyadicStairs
set_option autoImplicit false
namespace Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
open SignedOrderCore PairArithmetic

def scale4 : Nat → Int
  | 0 => 1
  | n+1 => 4 * scale4 n

def polarity (n : Nat) : Int := if even n then 1 else -1

def magnitudeStock : Nat → Int
  | 0 => 0
  | n+1 => 4 * magnitudeStock n + 1

def signedStock : Nat → Int
  | 0 => 0
  | n+1 => 4 * signedStock n + polarity n

theorem polarity_flip (n : Nat) : polarity (n+1) = -polarity n := by
  change (if !(even n) then (1:Int) else -1) = -(if even n then 1 else -1)
  cases even n <;> decide

theorem magnitude_telescope (n : Nat) : 3 * magnitudeStock n + 1 = scale4 n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [magnitudeStock,scale4,←h]
    rw [distribute,←slide,timesComm 3 4,slide,distribute 4]
    rw [asc]
    rfl

theorem signed_telescope (n : Nat) : 5 * signedStock n + polarity n = scale4 n := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [signedStock,scale4,←h,polarity_flip]
    rw [distribute,←slide,timesComm 5 4,slide,distribute 4,asc]
    have e (z : Int) : 5*z + -z = 4*z := by
      change (4+1)*z + -z = 4*z
      rw [distributeLeft,Int.one_mul,asc,inverse,Int.add_zero]
    rw [e]

#print axioms polarity_flip
#print axioms magnitude_telescope
#print axioms signed_telescope
end Spike.Stack.Twin.Secant.Strip.Survey.Scatter.Transform.Lattice.Stairs
