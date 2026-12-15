import MasonYunTangent1435
import MasonSquarefreeSplit1435
set_option autoImplicit false
namespace CoefficientPole.MasonRawNestedRadicals
open StockPolynomialPacking (Divides)
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockDerivativeStrip (next constant_readout)
open IntegerDegree (Degree)
open IntegerPseudoEuclid (Live combine_live)
open ListDegree (diffList last_exact lastDegree last_spec coefficients)
open PolynomialPowerWronskian (power)
open FinitePolynomialPacking (eval_identical)
open MasonSquarefreeSplit (eval_target swapped factor_into_power)
open SignedOrderCore PairArithmetic
abbrev Q (p : List Int) := (ActualStockGcd.derivativeCommon p).original.q

def deriveN (p : List Int) : Nat → List Int
  | 0 => p
  | n+1 => diffList (deriveN p n)

private theorem iter_shift (p : List Int) (n : Nat) :
    deriveN (diffList p) n = diffList (deriveN p n) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg diffList ih

theorem terminal_derivative {p : List Int} {n : Nat} (H : Degree (coefficients p) n) :
    Degree (coefficients (deriveN p n)) 0 := by
  induction n generalizing p with
  | zero => exact H
  | succ n ih =>
    rw [deriveN,←iter_shift]
    exact ih ((last_exact _ _).mp ((ListDegree.diff_last p n).mpr ((last_exact _ _).mpr H)))

private theorem one (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

def jet (p : List Int) (n : Nat) :
    Divides (next p) (product (power (Q p) (n+1)) (deriveN (next p) (n+1))) :=
  match n with
  | 0 => eval_target (fun x=>by
      rw [product_eval,product_eval]
      change eval x (Q p)*eval x (diffList (next p))=
        eval x (product (Q p) [1])*eval x (diffList (next p))
      rw [product_eval,one,timesComm (eval x (Q p)) 1,Int.one_mul]) StockYunTangent.base
  | n+1 => StockYunTangent.powerStep n StockYunTangent.base (jet p n)

def divisor_into_power (p : List Int) (hp : Live p) :
    Σ n, Divides (next p) (power (Q p) n) := by
  let G := next p
  have lg : Live G := combine_live p (diffList p) (.inl hp)
  cases e : lastDegree G with
  | none =>
    have F : False := by
      obtain ⟨i,N⟩ := lg
      have no := last_spec G
      rw [e] at no
      exact N (no i)
    exact False.elim F
  | some d =>
    cases d with
    | zero =>
      have D := (last_exact _ _).mp e
      refine ⟨0,coefficients G 0,D.2,power (Q p) 0,?_⟩
      apply eval_identifies
      intro x
      rw [scale_eval,product_eval,constant_readout D x]
    | succ d =>
      have D := (last_exact _ _).mp e
      have C := terminal_derivative D
      let s := coefficients (deriveN G (d+1)) 0
      let h := eval_target (Q:=scale s (power (Q p) (d+1)))
        (fun x=>by rw [product_eval,scale_eval,constant_readout C x,timesComm]) (jet p d)
      exact ⟨d+1,StockLinearClosure.clearScale C.2 h⟩

def adjacent (p : List Int) (hp : Live p) : Divides (Q (next p)) (Q p) := by
  let g := next p
  have hg : Live g := combine_live p (diffList p) (.inl hp)
  let D := (ActualStockGcd.derivativeCommon g).original
  let deg := StockQuotientDegree.recover D hg
  have Rlive : Live (Q g) := ⟨deg.quotient,deg.quotientExact.2⟩
  let H := divisor_into_power p hp
  exact factor_into_power (MasonYunRawSquarefree.actual g hg) Rlive H.1
    (StockEuclideanTransfer.trans (swapped D) H.2)

#print axioms terminal_derivative
#print axioms jet
#print axioms divisor_into_power
#print axioms adjacent
end CoefficientPole.MasonRawNestedRadicals
