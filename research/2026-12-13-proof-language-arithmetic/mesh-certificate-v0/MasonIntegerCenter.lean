import IntegerRootChainRebuild1200
import MasonUnitOrder
set_option autoImplicit false
namespace CoefficientPole.IntegerCenter
open IntegerSynthetic (rebuild divide eval RootChain)
open SignedOrderCore PairArithmetic
open ListDegree (coefficients)

private theorem cross_step (a b w z t : Int) :
    (w-b*z)-a*(z-b*t)=(w-a*z)-b*(z-a*t) := by
  have sm (x y z : Int) : x*(y-z)=x*y-x*z := by
    rw [timesComm x (y-z),subTimes,timesComm y x,timesComm z x]
  rw [sm,sm]
  have eq : a*(b*t)=b*(a*t) := switch a b t
  rw [eq]
  simp only [Int.sub_eq_add_neg,flipSum,Int.neg_neg]
  exact (asc w _ _).trans (by
    rw [←asc (-(b*z)) (-(a*z)),comm (-(b*z)),asc (-(a*z)),←asc w])

private theorem cross_tail (a b w z : Int) (q : List Int) :
    rebuild a (w-b*z) (rebuild b z q) =
      rebuild b (w-a*z) (rebuild a z q) := by
  induction q generalizing w z with
  | nil =>
    change [(w-b*z)-a*z,z]=[(w-a*z)-b*z,z]
    have h : (w-b*z)-a*z=(w-a*z)-b*z := by
      simp only [Int.sub_eq_add_neg]
      rw [asc w,comm (-(b*z)),←asc w]
    exact congrArg (fun v => [v,z]) h
  | cons t ts ih =>
    change ((w-b*z)-a*(z-b*t))::rebuild a (z-b*t) (rebuild b t ts)=
      ((w-a*z)-b*(z-a*t))::rebuild b (z-a*t) (rebuild a t ts)
    rw [cross_step,ih z t]


def recenter (s : Int) : List Int→List Int
  | [] => []
  | b::cs => rebuild (-s) b (recenter s cs)

private theorem zeroAdd (x : Int) : 0+x=x := (comm _ _).trans (Int.add_zero _)

private theorem cancelShift (x y : Int) : x+y-y=x := by
  rw [Int.sub_eq_add_neg,asc,inverse,Int.add_zero]

private theorem shiftMix (s r b x : Int) :
    (b+(-s)*x)-(r-s)*x=b-r*x := by
  rw [timesComm (-s),timesNeg,timesComm x s,subTimes]
  simp only [Int.sub_eq_add_neg,flipSum,Int.neg_neg]
  rw [shuffle,comm (-(s*x)) (s*x),inverse,Int.add_zero]

theorem transport_rebuild (s r b : Int) (q : List Int) :
    recenter s (rebuild r b q)=rebuild (r-s) b (recenter s q) := by
  induction q generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change rebuild (-s) (b-r*x) (recenter s (rebuild r x xs))=
      rebuild (r-s) b (rebuild (-s) x (recenter s xs))
    rw [ih]
    have h := cross_tail (-s) (r-s) (b+(-s)*x) x (recenter s xs)
    rw [shiftMix,cancelShift] at h
    exact h

private theorem rebuild_zero (b : Int) (q : List Int) : rebuild 0 b q=b::q := by
  induction q generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (b-0*x)::rebuild 0 x xs=b::x::xs
    rw [zeroTimes,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,ih]

theorem same_root (r b : Int) (q : List Int) :
    recenter r (rebuild r b q)=b::recenter r q := by
  rw [transport_rebuild,diag,rebuild_zero]

theorem head_rebuild (r b : Int) (q : List Int) :
    coefficients (rebuild r b q) 0=b-r*coefficients q 0 := by
  cases q with
  | nil =>
    change b=b-r*0
    rw [Int.mul_zero,Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero]
  | cons _ _ => rfl

theorem tail_rebuild (r b : Int) (q : List Int) (n : Nat) :
    coefficients (rebuild r b q) (n+1)=coefficients q n-r*coefficients q (n+1) := by
  induction q generalizing n b with
  | nil =>
    change 0=0-r*0
    rw [Int.mul_zero,diag]
  | cons x xs ih =>
    cases n with
    | zero => exact head_rebuild r x xs
    | succ n => exact ih x n

def linear (r : Int) : Series Int := coefficients [-r,1]

theorem rebuild_as_mul (r : Int) (q : List Int) (n : Nat) :
    coefficients (rebuild r 0 q) n=mul IntegerHost.rules (linear r) (coefficients q) n := by
  cases n with
  | zero =>
    rw [head_rebuild]
    change 0-r*coefficients q 0=(-r)*coefficients q 0
    rw [Int.sub_eq_add_neg,zeroAdd,timesComm (-r),timesNeg,timesComm (coefficients q 0) r]
  | succ n =>
    rw [tail_rebuild]
    let p := coefficients q
    change p n-r*p (n+1)=(-r)*p (n+1)+mul IntegerHost.rules (tail (linear r)) p n
    have unitHead (k : Nat) : tail (linear r) k=IntegerConvolution.one k := by cases k <;> rfl
    have un : mul IntegerHost.rules (tail (linear r)) p n=p n :=
      (IntegerConvolution.congruence _ _ _ _ unitHead (fun _=>rfl) n).trans
        (IntegerConvolution.unit p n)
    rw [un,Int.sub_eq_add_neg,comm (p n),timesComm (-r),timesNeg,timesComm (p (n+1)) r]

theorem centered_mul (s r : Int) (q : List Int) (n : Nat) :
    coefficients (recenter s (rebuild r 0 q)) n=
      mul IntegerHost.rules (linear (r-s)) (coefficients (recenter s q)) n := by
  rw [transport_rebuild,rebuild_as_mul]

#print axioms transport_rebuild
#print axioms same_root
#print axioms rebuild_as_mul
#print axioms centered_mul
end CoefficientPole.IntegerCenter

