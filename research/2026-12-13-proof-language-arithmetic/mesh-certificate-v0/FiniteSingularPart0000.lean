import CancellationOrder2350
set_option autoImplicit false
namespace CoefficientPole.FiniteSingularPart0000
open IntegerSynthetic (eval)
open IntegerRowArithmetic (plus scale product plus_eval scale_eval product_eval plus_coeff scale_coeff eval_identifies)
open ListDegree (coefficients)

def head (p : List Int) : Int := coefficients p 0

def step (B N : List Int) : List Int :=
  (plus (scale (head B) N) (scale (-head N) B)).tail

private theorem head_eval (p : List Int) (x : Int) :
    eval x p = head p + x*eval x p.tail := by
  cases p with
  | nil => simp [head,eval,coefficients]
  | cons c cs => rfl

theorem step_exact (B N : List Int) (x : Int) :
    head B*eval x N = head N*eval x B + x*eval x (step B N) := by
  let P := plus (scale (head B) N) (scale (-head N) B)
  have H : head P=0 := by
    unfold P head
    rw [plus_coeff,scale_coeff,scale_coeff,Int.neg_mul,Int.mul_comm (coefficients B 0)]
    omega
  have E := head_eval P x
  rw [H,Int.zero_add] at E
  change eval x P=x*eval x (step B N) at E
  unfold P at E
  rw [plus_eval,scale_eval,scale_eval,Int.neg_mul] at E
  omega

/-- Clear one more copy of B's leading coefficient at each step, so that
    every stored singular coefficient and the final residual stay integral.
    The first component has exactly k slots, even if it begins with zeros. -/
def compute (B : List Int) : Nat → List Int → List Int × List Int
  | 0, N => ([],N)
  | k+1, N =>
    let tail := compute B k (step B N)
    ((head B^k*head N)::tail.1,tail.2)

theorem slots (B N : List Int) (k : Nat) : (compute B k N).1.length=k := by
  induction k generalizing N with
  | zero => rfl
  | succ k h =>
    change (compute B k (step B N)).1.length+1=k+1
    rw [h]

theorem leading (B N : List Int) (k : Nat) :
    head (compute B (k+1) N).1=head B^k*head N := rfl

theorem exactValue (B N : List Int) (k : Nat) (x : Int) :
    head B^k*eval x N =
      eval x B*eval x (compute B k N).1 + x^k*eval x (compute B k N).2 := by
  induction k generalizing N with
  | zero => simp [compute,eval]
  | succ k h =>
    let T := (compute B k (step B N)).1
    let E := (compute B k (step B N)).2
    change head B^(k+1)*eval x N =
      eval x B*(head B^k*head N+x*eval x T)+x^(k+1)*eval x E
    have a := step_exact B N x
    have b : head B^k*eval x (step B N) = eval x B*eval x T + x^k*eval x E :=
      h (step B N)
    calc
      _ = head B^k*(head B*eval x N) := by rw [Int.pow_succ,Int.mul_assoc]
      _ = head B^k*(head N*eval x B+x*eval x (step B N)) := by rw [a]
      _ = eval x B*(head B^k*head N)+x*(head B^k*eval x (step B N)) := by
        rw [Int.mul_add]
        have P : head B^k*(head N*eval x B) = eval x B*(head B^k*head N) := by ac_rfl
        have Q : head B^k*(x*eval x (step B N)) = x*(head B^k*eval x (step B N)) := by ac_rfl
        rw [P,Q]
      _ = _ := by
        rw [b,Int.mul_add,Int.mul_add,Int.pow_succ,←Int.add_assoc]
        have P : x*(eval x B*eval x T) = eval x B*(x*eval x T) := by ac_rfl
        have Q : x*(x^k*eval x E) = x^k*x*eval x E := by ac_rfl
        rw [P,Q]

open PolynomialPowerWronskian (timesPower timesPower_eval)

private theorem identityRead (x : Int) : eval x [0,1]=x := by simp [eval]

/-- This equality is coefficient-wise, so it transports to exact rational
    reads via the repository's stocked coefficient equality theorem. -/
theorem exactCoefficients (B N : List Int) (k j : Nat) :
    coefficients (scale (head B^k) N) j =
      coefficients (plus (product B (compute B k N).1) (timesPower [0,1] (compute B k N).2 k)) j := by
  apply eval_identifies
  intro x
  rw [scale_eval,plus_eval,product_eval,timesPower_eval,identityRead]
  exact exactValue B N k x

#print axioms exactValue
#print axioms exactCoefficients
#print axioms slots
end CoefficientPole.FiniteSingularPart0000
