import IntegerJetRationalRead0050
set_option autoImplicit false
namespace CoefficientPole.IntegerJetCoherence0050
open ListDegree (coefficients)
open FiniteSingularPart0000 (head compute step)

 /-- An order increase changes storage by one common denominator factor,
     but changes none of the already produced jet coefficients. -/
theorem oneMore (B N : List Int) (k j : Nat) (J : j<k) :
    coefficients (compute B (k+1) N).1 j =
      head B * coefficients (compute B k N).1 j := by
  induction k generalizing N j with
  | zero => exact (Nat.not_lt_zero j J).elim
  | succ k I =>
    cases j with
    | zero =>
      change head B^(k+1)*head N=head B*(head B^k*head N)
      rw [Int.pow_succ,Int.mul_assoc,Int.mul_left_comm (head B) (head B^k)]
    | succ j =>
      change coefficients (compute B (k+1) (step B N)).1 j =
        head B * coefficients (compute B k (step B N)).1 j
      exact I (step B N) j (Nat.lt_of_succ_lt_succ J)

theorem higher (B N : List Int) (k j d : Nat) (J : j<k) :
    coefficients (compute B (k+d) N).1 j =
      head B ^ d * coefficients (compute B k N).1 j := by
  induction d with
  | zero => simp
  | succ d I =>
    rw [Nat.add_succ,oneMore B N (k+d) j (Nat.lt_of_lt_of_le J (Nat.le_add_right ..)),I]
    rw [Int.pow_succ,Int.mul_assoc,Int.mul_left_comm (head B) (head B^d)]

/-- Cross-multiplied rational coefficients agree at every higher order.
    This identity does not require division or even a nonzero stock. -/
theorem sameCoefficient (B N : List Int) (k j d : Nat) (J : j<k) :
    head B ^ k * coefficients (compute B (k+d) N).1 j =
      head B ^ (k+d) * coefficients (compute B k N).1 j := by
  have P (x : Int) (a b : Nat) : x^(a+b)=x^a*x^b := by
    induction b with
    | zero => simp
    | succ b I => rw [Nat.add_succ,Int.pow_succ,I,Int.pow_succ,Int.mul_assoc]
  rw [higher B N k j d J, P, Int.mul_assoc]

#print axioms oneMore
#print axioms sameCoefficient
end CoefficientPole.IntegerJetCoherence0050
