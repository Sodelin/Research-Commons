import MasonPolynomialContent1445
import MasonPrimitiveUnique1445
set_option autoImplicit false
namespace CoefficientPole.StockPolynomialContent
open ListDegree (coefficients)
open IntegerPseudoEuclid (Live)
open PairArithmetic SignedOrderCore

def euclid : Nat → Nat → Nat → Int×Int
  | 0,_,_ => (0,1)
  | _+1,0,_ => (0,1)
  | f+1,a+1,b =>
    let r := euclid f (b%(a+1)) (a+1)
    (r.2 + -(Int.ofNat (b/(a+1))*r.1),r.1)

theorem euclid_exact (f a b : Nat) (H : a≤f) :
    (euclid f a b).1*Int.ofNat a+(euclid f a b).2*Int.ofNat b =
      Int.ofNat (Nat.gcd a b) := by
  induction f generalizing a b with
  | zero =>
    cases a with
    | zero =>
      rw [Nat.gcd_zero_left]
      change (0:Int)*0+1*Int.ofNat b=_
      rw [Int.mul_zero,Int.one_mul,comm 0,Int.add_zero]
    | succ a => exact False.elim (Nat.not_succ_le_zero _ H)
  | succ f ih =>
    cases a with
    | zero =>
      rw [Nat.gcd_zero_left]
      change (0:Int)*0+1*Int.ofNat b=_
      rw [Int.mul_zero,Int.one_mul,comm 0,Int.add_zero]
    | succ a =>
      have L : b%(a+1)≤f := Nat.le_of_lt_succ
        (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.zero_lt_succ a)) H)
      let r := euclid f (b%(a+1)) (a+1)
      let q := Int.ofNat (b/(a+1))
      let m := Int.ofNat (b%(a+1))
      let k := Int.ofNat (a+1)
      have eq : m+k*q=Int.ofNat b :=
        congrArg Int.ofNat (Nat.mod_add_div b (a+1))
      rw [Nat.gcd_add_one]
      change (r.2+ -(q*r.1))*k+r.1*Int.ofNat b=
        Int.ofNat (Nat.gcd (b%(a+1)) (a+1))
      have E := ih (b%(a+1)) (a+1) L
      change r.1*m+r.2*k=_ at E
      rw [←eq,distributeLeft,timesComm (-(q*r.1)) k,timesNeg]
      have rearr : k*(q*r.1)=r.1*(k*q) := by rw [timesComm q r.1,switch k r.1]
      rw [rearr,distribute,asc,←asc (-(r.1*(k*q))),
        comm (-(r.1*(k*q))) (r.1*m),asc (r.1*m),comm (-(r.1*(k*q))) (r.1*(k*q)),
        inverse,Int.add_zero,comm (r.2*k)]
      exact E

def egcd (a b : Nat) : Int×Int := euclid a a b

def signedWeight (x w : Int) : Int :=
  match x with
  | .ofNat _ => w
  | .negSucc _ => -w

theorem signed_exact (x w : Int) : signedWeight x w*x=w*Int.ofNat x.natAbs := by
  cases x with
  | ofNat n => rfl
  | negSucc n =>
    change (-w)*(-(Int.ofNat (n+1)))=w*Int.ofNat (n+1)
    rw [timesNeg,timesComm (-w),timesNeg,Int.neg_neg,timesComm]

def liftTerms (w : Int) (ts : List (Nat×Int)) : List (Nat×Int) :=
  ts.map (fun k=>(k.1+1,w*k.2))

private theorem lifted (x w : Int) (p : List Int) (ts : List (Nat×Int)) :
    MasonPrimitiveUnique.content (x::p) (liftTerms w ts)=w*MasonPrimitiveUnique.content p ts := by
  induction ts with
  | nil => exact (Int.mul_zero _).symm
  | cons head ts ih =>
    obtain ⟨k,v⟩ := head
    change (w*v)*coefficients p k+MasonPrimitiveUnique.content (x::p) (liftTerms w ts)
      =w*(v*coefficients p k+MasonPrimitiveUnique.content p ts)
    rw [ih,distribute,slide]

def terms : List Int → List (Nat×Int)
  | [] => []
  | x::xs =>
    let r := egcd x.natAbs (content xs)
    (0,signedWeight x r.1)::liftTerms r.2 (terms xs)

theorem terms_exact (p : List Int) :
    MasonPrimitiveUnique.content p (terms p)=Int.ofNat (content p) := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    let r := egcd x.natAbs (content xs)
    change signedWeight x r.1*x+MasonPrimitiveUnique.content (x::xs) (liftTerms r.2 (terms xs))=
      Int.ofNat (Nat.gcd x.natAbs (content xs))
    rw [signed_exact,lifted,ih]
    exact euclid_exact _ _ _ (Nat.le_refl _)

def unitTerms {p : List Int} (H : Live p) :
    {t : List (Nat×Int) // MasonPrimitiveUnique.content (primitive p) t=1} :=
  ⟨terms (primitive p),(terms_exact _).trans (congrArg Int.ofNat (primitive_one H))⟩

#print axioms euclid_exact
#print axioms terms_exact
#print axioms unitTerms
end CoefficientPole.StockPolynomialContent
