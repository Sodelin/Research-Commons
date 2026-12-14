import ProductName
import Init.Omega
set_option autoImplicit false
namespace ExponentialReceipt
abbrev G := Int × Int
def mul (z w : G) : G := (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
def add (z w : G) : G := (z.1+w.1,z.2+w.2)
def sc (r : Int) (z : G) : G := (r*z.1,r*z.2)
def power (z : G) : Nat → G
  | 0 => (1,0)
  | n+1 => mul z (power z n)
def num (r : Int) (z : G) : Nat → G
  | 0 => (1,0)
  | n+1 => add (sc ((n+1)*r) (num r z n)) (power z (n+1))
def stock (r : Int) (n : Nat) : Int := r^n * (ProductName.D n : Int)

theorem stock_step (r : Int) (n : Nat) :
    stock r (n+1) = ((n+1)*r)*stock r n := by
  simp only [stock,ProductName.D,Int.natCast_mul,Int.natCast_succ,Int.pow_succ,
    Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

-- At every finite order, the difference from the previous receipt is
-- exactly the next term, when read over the new stock.
theorem one_more (r : Int) (z : G) (n : Nat) :
    sc (stock r n) (num r z (n+1)) =
    add (sc (stock r (n+1)) (num r z n)) (sc (stock r n) (power z (n+1))) := by
  rw [num,stock_step]
  apply Prod.ext <;>
    simp only [add,sc,Int.mul_add,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]

theorem real_power (r : Int) (n : Nat) : power (r,0) n=(r^n,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power,ih,Int.pow_succ]
    simp [mul,Int.mul_comm]

-- The real-unit slice is exactly the previously constructed Euler
-- recurrence, before taking any limit and without assuming exp exists.
theorem at_one (r : Int) (n : Nat) :
    num r (r,0) n=(r^n*(ProductName.P n:Int),0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [num,ih,real_power,ProductName.P,Int.natCast_add,Int.natCast_mul,
      Int.natCast_succ]
    apply Prod.ext <;>
      simp only [sc,add,Int.mul_zero,Int.add_zero,Int.mul_add,Int.mul_one,Int.pow_succ,
        Int.natCast_one,Int.one_mul,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] <;> omega

-- The corresponding imaginary slice rotates each term exactly once;
-- the analytic period is not assumed by this finite recurrence.
theorem imaginary_clock (r : Int) (n : Nat) :
    power (0,r) (n+4) = sc (r*r*r*r) (power (0,r) n) := by
  rw [show n+4 = (((n+1)+1)+1)+1 by omega,power,power,power,power]
  apply Prod.ext <;>
    simp [mul,sc,Int.mul_neg,Int.neg_mul,Int.neg_neg,Int.mul_assoc]

#print axioms one_more
#print axioms at_one
#print axioms imaginary_clock
end ExponentialReceipt
