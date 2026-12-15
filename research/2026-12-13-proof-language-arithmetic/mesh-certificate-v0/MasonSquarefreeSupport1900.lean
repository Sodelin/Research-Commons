import MasonRawMultiplicityBasis1440
import MasonLiteralRationalLcm1820
set_option autoImplicit false
namespace CoefficientPole.MasonSquarefreeSupport
open MasonRawMultiplicityBasis (Basis powers)
open StockDerivativeStrip (orderedProduct)
open IntegerRowArithmetic (product product_eval scale scale_eval eval_identifies)
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open MasonGeneralRationalABC (Row)
open MasonLiteralRationalLcm (QDiv fromStocked)

private theorem one (x : Int) : eval x [1]=1 := by
  change 1+x*0=1
  rw [Int.mul_zero,Int.add_zero]

private theorem powEval (p : List Int) (n : Nat) (x : Int) :
    eval x (power p n) = (eval x p)^n := by
  induction n with
  | zero => exact one x
  | succ n ih =>
    change eval x (product p (power p n)) = _
    rw [product_eval,ih,Int.pow_succ,Int.mul_comm]

private theorem powMul (a b : Int) (n : Nat) : (a*b)^n=a^n*b^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,Int.pow_succ a,Int.pow_succ b,ih]; ac_rfl

private theorem onePow (n : Nat) : (1:Int)^n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ,ih,Int.one_mul]

private theorem powAdd (x : Int) (n m : Nat) : x^n*x^m=x^(n+m) := by
  induction m with
  | zero => rw [Int.pow_zero,Int.mul_one,Nat.add_zero]
  | succ m ih => rw [show n + m.succ = (n + m)+1 from Nat.add_succ n m,Int.pow_succ x m,Int.pow_succ x (n+m),← Int.mul_assoc,ih]

def excess (d k : Nat) : List (List Int) → List Int
  | [] => [1]
  | p::ps => product (power p (d-k)) (excess d (k+1) ps)

private theorem evalLower (xs : List (List Int)) (k : Nat) (x : Int) :
    eval x (powers (k+1) xs) = eval x (orderedProduct xs) * eval x (powers k xs) := by
  induction xs generalizing k with
  | nil => rw [powers,powers,orderedProduct,one,Int.one_mul]
  | cons p ps ih =>
    simp only [powers,orderedProduct,product_eval,powEval,Int.pow_succ (eval x p) k,ih]
    ac_rfl

private theorem evalUpper (xs : List (List Int)) (d k : Nat) (x : Int)
    (H : k+xs.length ≤ d+1) :
    eval x (power (orderedProduct xs) d) = eval x (powers k xs) * eval x (excess d k xs) := by
  induction xs generalizing k with
  | nil =>
    simp only [powers,excess,orderedProduct,powEval,one,onePow,Int.one_mul]
  | cons p ps ih =>
    have K : k ≤ d := by simp only [List.length_cons] at H; omega
    have T : k+1+ps.length ≤ d+1 := by simp only [List.length_cons] at H; omega
    have P : (eval x p)^d = (eval x p)^k * (eval x p)^(d-k) := by
      rw [powAdd,Nat.add_sub_of_le K]
    simp only [orderedProduct,powers,excess,powEval,product_eval,powMul]
    have I := ih (k+1) T
    rw [powEval] at I
    rw [P,I]
    ac_rfl

def support {p : Row} (B : Basis p.num) : Row := ⟨orderedProduct B.rows,1,by decide⟩

def supportPower {p : Row} (B : Basis p.num) (d : Nat) : Row :=
  ⟨power (support B).num d,1,by decide⟩

def lower {p : Row} (B : Basis p.num) : QDiv (support B) p := by
  apply fromStocked
  refine ⟨B.l,B.liveL,scale B.r (powers 0 B.rows),?_⟩
  apply eval_identifies
  intro x
  have E := FinitePolynomialPacking.eval_identical _ _ B.coeff x
  rw [scale_eval,scale_eval,evalLower _ 0 x] at E
  change eval x (scale B.l p.num) = eval x (product (orderedProduct B.rows) (scale B.r (powers 0 B.rows)))
  rw [scale_eval,product_eval,scale_eval,E]
  ac_rfl

def upper {p : Row} (B : Basis p.num) (d : Nat) (D : B.rows.length ≤ d) :
    QDiv p (supportPower B d) := by
  apply fromStocked
  refine ⟨B.r,B.liveR,scale B.l (excess d 1 B.rows),?_⟩
  apply eval_identifies
  intro x
  have E := FinitePolynomialPacking.eval_identical _ _ B.coeff x
  rw [scale_eval,scale_eval] at E
  change eval x (scale B.r (power (orderedProduct B.rows) d)) = eval x (product p.num (scale B.l (excess d 1 B.rows)))
  rw [scale_eval,product_eval,scale_eval,evalUpper B.rows d 1 x (by omega),← Int.mul_assoc,← E]
  ac_rfl

def exactSupport {p : Row} (B : Basis p.num) :
    QDiv (support B) p × QDiv p (supportPower B B.rows.length) :=
  ⟨lower B,upper B _ (Nat.le_refl _)⟩

#print axioms lower
#print axioms upper
#print axioms exactSupport
end CoefficientPole.MasonSquarefreeSupport
