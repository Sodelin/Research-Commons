import IntegerJetCoherence0050
set_option autoImplicit false
namespace CoefficientPole.IntegerJetConvolution0050
open ListDegree (coefficients)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (scale product scale_coeff plus_coeff eval_identifies)
open PolynomialPowerWronskian (timesPower timesPower_eval)
open FiniteSingularPart0000 (compute head)

def pad (k : Nat) (p : List Int) : List Int :=
  match k with
  | 0 => p
  | k+1 => 0::pad k p

private theorem padEval (x : Int) (p : List Int) (k : Nat) :
    eval x (pad k p)=x^k*eval x p := by
  induction k with
  | zero => simp [pad]
  | succ k I =>
    change 0+x*eval x (pad k p)=_
    rw [Int.zero_add,I,Int.pow_succ]
    ac_rfl

private theorem padZero (p : List Int) (k j : Nat) (J : j<k) :
    coefficients (pad k p) j=0 := by
  induction k generalizing j with
  | zero => exact (Nat.not_lt_zero j J).elim
  | succ k I =>
    cases j with
    | zero => rfl
    | succ j => exact I j (Nat.lt_of_succ_lt_succ J)

theorem lowVanishing (p : List Int) (k j : Nat) (J : j<k) :
    coefficients (timesPower [0,1] p k) j=0 := by
  have E := eval_identifies (timesPower [0,1] p k) (pad k p) (fun x => by
    rw [timesPower_eval,padEval]
    have U : eval x [0,1]=x := by simp [eval]
    rw [U])
  exact (E j).trans (padZero p k j J)

/-- The finite jet satisfies the usual truncated product equation in
    every coefficient below the requested length after stock clearing. -/
theorem convolution (B N : List Int) (k j : Nat) (J : j<k) :
    coefficients (product B (compute B k N).1) j=head B^k*coefficients N j := by
  have C := FiniteSingularPart0000.exactCoefficients B N k j
  rw [plus_coeff,lowVanishing _ _ _ J,Int.add_zero,scale_coeff] at C
  exact C.symm

#print axioms lowVanishing
#print axioms convolution
end CoefficientPole.IntegerJetConvolution0050
