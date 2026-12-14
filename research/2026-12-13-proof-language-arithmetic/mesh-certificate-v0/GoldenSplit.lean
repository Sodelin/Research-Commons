import Init
import Init.Omega
set_option autoImplicit false
namespace GoldenSplit

-- Formal coefficient pairs a+bφ with the rewrite φφ ↦ φ+1.
-- At this layer there is no real-number constant, logarithm or angle.
abbrev Pair := Int × Int
def plus (x y : Pair) : Pair := (x.1+y.1,x.2+y.2)
def prod (x y : Pair) : Pair :=
  (x.1*y.1+x.2*y.2,x.1*y.2+x.2*y.1+x.2*y.2)
def one : Pair := (1,0)
def phi : Pair := (0,1)
def large : Pair := (-1,1)
def small : Pair := (2,-1)

theorem split : plus small large=one ∧ prod phi small=large ∧ prod phi large=one := by decide

theorem forwardClock (a b : Int) : prod phi (a,b) = (b,a+b) := by
  simp [prod,phi,Int.add_comm]

theorem undoClock (a b : Int) : prod large (a,b) = (b-a,a) := by
  apply Prod.ext <;> simp only [prod,large,Int.neg_mul,Int.one_mul] <;> omega

-- Any integer-scaled interpretation of the relation has these identical
-- cleared identities. The actual positive root lies between one and two;
-- ordering and a completed real interpretation are separate.
def coord (p q : Int) (x : Pair) := q*x.1+p*x.2
theorem eval_mul (p q : Int) (h : p*p=p*q+q*q) (x y : Pair) :
    q*coord p q (prod x y)=coord p q x * coord p q y := by
  simp only [coord,prod,Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  have e := congrArg (fun z : Int => x.2*y.2*z) h
  simp only [Int.mul_add,Int.add_mul,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] at e
  omega

#print axioms split
#print axioms forwardClock
#print axioms undoClock
#print axioms eval_mul
end GoldenSplit
