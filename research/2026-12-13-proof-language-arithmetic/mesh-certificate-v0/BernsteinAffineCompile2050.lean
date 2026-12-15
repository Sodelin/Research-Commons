import BernsteinRawCompile2045
import BernsteinSplitGeneric2040
set_option autoImplicit false
namespace CoefficientPole.BernsteinAffineCompile2050
open BernsteinGeneric2035 (eval constant)
open BernsteinSplitGeneric2040 (reverse reverse_exact linear summed)
open BernsteinTimesRight (push)
open RawNumeratorZero (stock)
open BernsteinRawCompile (scale denom)

def timesLeft (n : Nat) (c : Nat → Int) : Nat → Int :=
  reverse (n+1) (push (reverse n c))

theorem timesLeft_exact (n : Nat) (c : Nat → Int) (u v : Int) :
    eval (timesLeft n c) u v (n+1) = (Int.ofNat n+1)*u*eval c u v n := by
  rw [timesLeft,reverse_exact,BernsteinTimesRight.exact,reverse_exact]

def controls (S A B : Int) : List Int → Nat → Int
  | [] => fun _ => 0
  | c::cs => fun i =>
      scale (c::cs)*c*S^(cs.length+1) +
      (A*timesLeft cs.length (controls S A B cs) i +
       B*push (controls S A B cs) i)

private theorem mul_power (a b : Int) (n : Nat) : (a*b)^n = a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n I =>
    simp only [Int.pow_succ,I]
    ac_rfl

theorem exact (S A B : Int) (cs : List Int) (u v : Int) :
    eval (controls S A B cs) u v cs.length =
      scale cs*(stock (A*u+B*v) (S*(u+v)) cs).1 := by
  induction cs with
  | nil => simp [controls,scale,stock,eval]
  | cons c cs I =>
    change eval (fun i =>
      scale (c::cs)*c*S^(cs.length+1) +
      (A*timesLeft cs.length (controls S A B cs) i +
       B*push (controls S A B cs) i)) u v (cs.length+1) =
      scale (c::cs)*((A*u+B*v)*(stock (A*u+B*v) (S*(u+v)) cs).1+
        c*((S*(u+v))*(stock (A*u+B*v) (S*(u+v)) cs).2))
    rw [summed,constant,linear,timesLeft_exact,BernsteinTimesRight.exact,I,denom,
      ←Int.pow_succ',mul_power]
    simp only [scale,Int.mul_add,Int.add_mul]
    ac_rfl

def exampleRow : List Int := [3,-2,5]
#eval (List.range 4).map (controls 6 (-9) 14 exampleRow)
#print axioms timesLeft_exact
#print axioms exact
end CoefficientPole.BernsteinAffineCompile2050
