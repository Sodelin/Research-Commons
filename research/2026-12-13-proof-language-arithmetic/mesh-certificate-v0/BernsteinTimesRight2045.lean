import BernsteinGeneric2035
set_option autoImplicit false
namespace CoefficientPole.BernsteinTimesRight
open CoefficientPole.BernsteinGeneric2035 (eval)

def push (c : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => (Int.ofNat i + 1)*c i

theorem additive (c d : Nat → Int) (u v : Int) (n : Nat) :
    eval (fun i => c i+d i) u v n = eval c u v n + eval d u v n := by
  induction n generalizing c d with
  | zero => rfl
  | succ n I =>
    simp only [eval,I,Int.mul_add]
    ac_rfl

private theorem ofNat_succ (n : Nat) : Int.ofNat (n+1) = Int.ofNat n + 1 := rfl

theorem shift (c : Nat → Int) (i : Nat) :
    push c (i+1) = push (fun j => c (j+1)) i + c i := by
  cases i with
  | zero => simp [push]
  | succ i =>
    simp only [push,ofNat_succ,Int.add_mul]
    simp only [Int.one_mul,Int.add_assoc]

theorem exact (c : Nat → Int) (u v : Int) (n : Nat) :
    eval (push c) u v (n+1) = (Int.ofNat n + 1)*v*eval c u v n := by
  induction n generalizing c with
  | zero => simp [eval,push]
  | succ n I =>
    have E : (fun i => push c (i+1)) =
        (fun i => push (fun j => c (j+1)) i + c i) := funext (shift c)
    change u*eval (push c) u v (n+1)+v*eval (fun i => push c (i+1)) u v (n+1) =
      (Int.ofNat (n+1)+1)*v*eval c u v (n+1)
    rw [E,additive,I c,I (fun j => c (j+1)), ofNat_succ n]
    simp only [eval,ofNat_succ,Int.add_mul,Int.mul_add,Int.one_mul]
    ac_rfl

def exampleControls : Nat → Int := push (fun i => (Int.ofNat i)+2)
#eval (exampleControls 0,exampleControls 1,exampleControls 2,exampleControls 3)
#print axioms additive
#print axioms shift
#print axioms exact
end CoefficientPole.BernsteinTimesRight
