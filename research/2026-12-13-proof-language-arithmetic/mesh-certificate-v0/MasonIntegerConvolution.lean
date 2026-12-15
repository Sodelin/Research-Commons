import MasonCoprimePacking
import MasonIntegerCoefficients
set_option autoImplicit false
namespace CoefficientPole.IntegerConvolution
open IntegerHost (rules)
open PairArithmetic (asc comm timesComm zeroTimes distribute distributeLeft shuffle)
open SignedOrderCore (slide)

private def S := Series Int
private def M := mul rules
private def plus := PolynomialPacking.sum rules
def one : S := fun i=>match i with | 0 => 1 | _+1 => 0

private theorem zeroAdd (x : Int) : 0+x=x := (comm _ _).trans (Int.add_zero _)

private theorem leftNil (p q : S) (h : ∀ k, p k=0) (n : Nat) : M p q n=0 := by
  induction n generalizing p with
  | zero => change p 0*q 0=0; rw [h,zeroTimes]
  | succ n ih =>
    change p 0*q (n+1)+M (tail p) q n=0
    rw [h,zeroTimes,ih (tail p) (fun k=>h (k+1)),Int.add_zero]

theorem unit (p : S) (n : Nat) : M one p n=p n := by
  cases n with
  | zero => exact Int.one_mul _
  | succ n =>
    change 1*p (n+1)+M (tail one) p n=p (n+1)
    rw [Int.one_mul,leftNil (tail one) p (fun _=>rfl),Int.add_zero]

theorem congruence (p q r s : S) (l : ∀ k,p k=q k) (h : ∀ k,r k=s k) (n : Nat) :
    M p r n=M q s n := by
  induction n generalizing p q with
  | zero => change p 0*r 0=q 0*s 0; rw [l,h]
  | succ n ih =>
    change p 0*r (n+1)+M (tail p) r n=q 0*s (n+1)+M (tail q) s n
    rw [l,h,ih (tail p) (tail q) (fun k=>l (k+1))]

theorem add_left (p q r : S) (n : Nat) : M (plus p q) r n=M p r n+M q r n := by
  induction n generalizing p q with
  | zero => exact distributeLeft _ _ _
  | succ n ih =>
    change (p 0+q 0)*r (n+1)+M (plus (tail p) (tail q)) r n=
      (p 0*r (n+1)+M (tail p) r n)+(q 0*r (n+1)+M (tail q) r n)
    rw [distributeLeft,ih]
    exact shuffle _ _ _ _

theorem add_right (p q r : S) (n : Nat) : M p (plus q r) n=M p q n+M p r n := by
  induction n generalizing p with
  | zero => exact distribute _ _ _
  | succ n ih =>
    change p 0*(q (n+1)+r (n+1))+M (tail p) (plus q r) n=
      (p 0*q (n+1)+M (tail p) q n)+(p 0*r (n+1)+M (tail p) r n)
    rw [distribute,ih]
    exact shuffle _ _ _ _

private def scale (x : Int) (p : S) : S := fun k=>x*p k

theorem mul_scale (x : Int) (p q : S) (n : Nat) : M (scale x p) q n=x*M p q n := by
  induction n generalizing p with
  | zero => exact slide _ _ _
  | succ n ih =>
    change (x*p 0)*q (n+1)+M (scale x (tail p)) q n=
      x*(p 0*q (n+1)+M (tail p) q n)
    rw [slide,ih,distribute]

theorem associative (p q r : S) (n : Nat) : M (M p q) r n=M p (M q r) n := by
  induction n generalizing p with
  | zero => exact slide _ _ _
  | succ n ih =>
    change (p 0*q 0)*r (n+1)+M (plus (scale (p 0) (tail q)) (M (tail p) q)) r n=
      p 0*(q 0*r (n+1)+M (tail q) r n)+M (tail p) (M q r) n
    rw [add_left,mul_scale,ih,←asc,slide,←distribute]

private theorem head_right (p q : S) (n : Nat) :
    M p q (n+1)=p (n+1)*q 0+M p (tail q) n := by
  induction n generalizing p with
  | zero =>
    change p 0*q 1+p 1*q 0=p 1*q 0+p 0*q 1
    exact comm _ _
  | succ n ih =>
    change p 0*q (n+1+1)+M (tail p) q (n+1)=
      p (n+1+1)*q 0+(p 0*q (n+1+1)+M (tail p) (tail q) n)
    rw [ih]
    exact (asc _ _ _).symm.trans ((congrArg (fun z=>z+M (tail p) (tail q) n) (comm _ _)).trans (asc _ _ _))

theorem commutative (p q : S) (n : Nat) : M p q n=M q p n := by
  induction n generalizing p q with
  | zero => exact timesComm _ _
  | succ n ih =>
    rw [head_right q p n]
    change p 0*q (n+1)+M (tail p) q n=q (n+1)*p 0+M q (tail p) n
    rw [timesComm (p 0),ih]

def laws : PolynomialPacking.Laws rules where
  one := one
  unit := unit
  assoc := associative
  commute := commutative
  dist := add_right
  addCongr := fun l h k=>(congrArg (fun x=>x+_) (l k)).trans (congrArg (fun z=>_+z) (h k))
  mulCongr := fun l h=>congruence _ _ _ _ l h

#print axioms associative
#print axioms commutative
#print axioms laws
end CoefficientPole.IntegerConvolution

