import MasonListDegree
import SignedOrderCore
set_option autoImplicit false
namespace CoefficientPole.IntegerSynthetic
open SignedOrderCore PairArithmetic

def eval (x : Int) : List Int → Int
  | [] => 0
  | a::as => a+x*eval x as

/-- Return the remainder and ascending-coefficient quotient row. -/
def divide (r : Int) : List Int → Int × List Int
  | [] => (0,[])
  | [a] => (a,[])
  | a::b::bs =>
    let q := divide r (b::bs)
    (a+r*q.1,q.1::q.2)

private theorem expand (a x r v q : Int) :
    a+x*(v+(x-r)*q) = (a+r*v)+(x-r)*(v+x*q) := by
  have e : (r*v+(x-r)*v)=x*v := by
    rw [subTimes]
    rw [Int.sub_eq_add_neg,←asc,comm (r*v) (x*v),asc,inverse,Int.add_zero]
  have m : x*((x-r)*q)=(x-r)*(x*q) := switch _ _ _
  rw [distribute x, m, distribute (x-r),asc a (r*v),
    ←asc (r*v) ((x-r)*v),e]

theorem divide_identity (r x : Int) (p : List Int) :
    eval x p=(divide r p).1+(x-r)*eval x (divide r p).2 := by
  induction p with
  | nil =>
    change (0:Int)=0+(x-r)*0
    rw [Int.mul_zero,Int.add_zero]
  | cons a t ih =>
    cases t with
    | nil =>
      change a+x*0=a+(x-r)*0
      rw [Int.mul_zero,Int.mul_zero]
    | cons b ts =>
      change a+x*eval x (b::ts)=
        (a+r*(divide r (b::ts)).1) + (x-r)*((divide r (b::ts)).1+x*eval x (divide r (b::ts)).2)
      rw [ih]
      exact expand _ _ _ _ _

theorem remainder (r : Int) (p : List Int) : eval r p=(divide r p).1 := by
  exact (divide_identity r r p).trans (show _ from by rw [diag,zeroTimes,Int.add_zero])

theorem factor_exact (r : Int) (p : List Int) (h : eval r p=0) :
    ∀ x, eval x p=(x-r)*eval x (divide r p).2 := by
  intro x
  rw [divide_identity r x p,←remainder,h,comm 0,Int.add_zero]

/-- A root witness and equality-following factor certificate are
    equivalent; the quotient itself is the executable division output. -/
theorem factor_iff (r : Int) (p : List Int) :
    eval r p=0 ↔ ∀ x, eval x p=(x-r)*eval x (divide r p).2 :=
  ⟨factor_exact r p,fun h=>(h r).trans (by rw [diag,zeroTimes])⟩

theorem length_drop (r : Int) (p : List Int) : (divide r p).2.length=p.length-1 := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b bs => exact congrArg Nat.succ ih

theorem fixture :
    divide 2 [4,-4,1] = (0,[-2,1]) ∧ divide 2 [-2,1] = (0,[1]) := ⟨rfl,rfl⟩

#print axioms divide_identity
#print axioms remainder
#print axioms factor_exact
#print axioms factor_iff
#print axioms length_drop
#print axioms fixture
end CoefficientPole.IntegerSynthetic
