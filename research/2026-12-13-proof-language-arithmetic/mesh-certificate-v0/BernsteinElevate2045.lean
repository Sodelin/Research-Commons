import BernsteinSplitGeneric2040
set_option autoImplicit false
namespace CoefficientPole.BernsteinElevate2045
open BernsteinGeneric2035 (eval)
open BernsteinSplitGeneric2040 (shift summed)

/-- Raise degree from k-1 to k without division, using stock multiplier k. -/
def elevate (k : Nat) (c : Nat → Int) (i : Nat) : Int :=
  ((k:Int)-(i:Int))*c i + (i:Int)*c (i-1)

theorem first (k : Nat) (c : Nat → Int) (i : Nat) :
    elevate (k+1) c i = elevate k c i + c i := by
  unfold elevate
  rw [show ((k+1:Nat):Int)-(i:Int) = ((k:Int)-(i:Int))+1 by omega, Int.add_mul,Int.one_mul]
  ac_rfl

theorem second (k : Nat) (c : Nat → Int) (i : Nat) :
    shift (elevate (k+1) c) i = elevate k (shift c) i + c i := by
  cases i with
  | zero => simp [shift,elevate,Int.ofNat_succ,Int.sub_eq_add_neg,Int.add_assoc, Int.add_mul]
  | succ i =>
    change (((k+1:Nat):Int)-((i+1+1:Nat):Int))*c (i+1+1) +
      ((i+1+1:Nat):Int)*c (i+1+1-1) =
      ((k:Int)-((i+1:Nat):Int))*c (i+1+1) + ((i+1:Nat):Int)*c ((i+1-1)+1) + c (i+1)
    rw [show ((k+1:Nat):Int)-((i+1+1:Nat):Int)=(k:Int)-((i+1:Nat):Int) by omega,
      show ((i+1+1:Nat):Int)=((i+1:Nat):Int)+1 by omega,
      show i+1+1-1=i+1 by omega,show i+1-1=i by omega,
      Int.add_mul,Int.one_mul,Int.add_assoc]

theorem exact (n : Nat) (c : Nat → Int) (u v : Int) :
    eval (elevate (n+1) c) u v (n+1) =
      ((n+1:Nat):Int)*(u+v)*eval c u v n := by
  induction n generalizing c with
  | zero =>
    simp [eval,shift,elevate,Int.add_mul]
  | succ n I =>
    change u*eval (elevate (n+1+1) c) u v (n+1) +
      v*eval (shift (elevate (n+1+1) c)) u v (n+1) =
      ((n+1+1:Nat):Int)*(u+v)*eval c u v (n+1)
    have L : eval (elevate (n+1+1) c) u v (n+1) =
        eval (elevate (n+1) c) u v (n+1) + eval c u v (n+1) := by
      rw [←summed]
      exact BernsteinGeneric2035.congr u v (n+1) (fun i _ => first _ c i)
    have R : eval (shift (elevate (n+1+1) c)) u v (n+1) =
        eval (elevate (n+1) (shift c)) u v (n+1) + eval c u v (n+1) := by
      rw [←summed]
      exact BernsteinGeneric2035.congr u v (n+1) (fun i _ => second _ c i)
    rw [L,R,I,I,show ((n+1+1:Nat):Int)=((n+1:Nat):Int)+1 by omega]
    change u*(((n+1:Nat):Int)*(u+v)*eval c u v n + (u*eval c u v n + v*eval (shift c) u v n)) +
      v*(((n+1:Nat):Int)*(u+v)*eval (shift c) u v n + (u*eval c u v n + v*eval (shift c) u v n)) =
      (((n+1:Nat):Int)+1)*(u+v)*(u*eval c u v n + v*eval (shift c) u v n)
    simp only [Int.mul_add,Int.add_mul,Int.one_mul]
    ac_rfl

def nearQuad (i : Nat) : Int := ([65537,-196607,589825] : List Int)[i]?.getD 0
def nearQuartic : Nat → Int := elevate 4 (elevate 3 nearQuad)
#eval (List.range 5).map nearQuartic
example : (List.range 5).map nearQuartic = [786444,-786420,-262132,2359308,7077900] := by decide

theorem twoSteps (n : Nat) (c : Nat → Int) (u v : Int) :
    eval (elevate (n+2) (elevate (n+1) c)) u v (n+2) =
      ((n+2:Nat):Int)*((n+1:Nat):Int)*(u+v)*(u+v)*eval c u v n := by
  rw [exact (n+1),exact n]
  ac_rfl

#print axioms first
#print axioms second
#print axioms exact
#print axioms twoSteps
end CoefficientPole.BernsteinElevate2045
