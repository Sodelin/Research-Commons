import Std
namespace ReflectTelescoping

def acc (f : Int → Int) (d x : Int) : Nat → Int
  | 0 => 0
  | m+1 => f x + acc f d (x-d) m

theorem telescope (u f : Int → Int) (d : Int)
    (h : ∀ x, f x = u x - u (x-d)) (x : Int) (m : Nat) :
    acc f d x m = u x - u (x-(m:Int)*d) := by
  induction m generalizing x with
  | zero => simp [acc]
  | succ m ih =>
    simp only [acc,h,ih]
    have hx : x-d-(m:Int)*d = x-((m+1:Nat):Int)*d := by
      simp only [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
    rw [hx]
    omega

theorem recover (u f : Int → Int) (d x : Int) (m : Nat)
    (difference : ∀ y, f y = u y - u (y-d))
    (cutoff : u (x-(m:Int)*d) = 0) :
    acc f d x m = u x := by
  rw [telescope u f d difference x m, cutoff, Int.sub_zero]

#print axioms recover
end ReflectTelescoping
