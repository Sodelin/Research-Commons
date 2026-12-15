import MasonPseudoEuclid
import MasonDerivativeCommon1305
import MasonEuclideanTransfer1315
set_option autoImplicit false
namespace CoefficientPole.ActualStockGcd
open IntegerPseudoDivision (pseudoDivide run_cert)
open IntegerPseudoEuclid
open StockEuclideanTransfer (Trace common greatest)
open StockPolynomialPacking (Divides)
open ListDegree (lastDegree coefficients)

def run_trace (f : Nat) (p q : List Int) (enough : IntegerPseudoDivision.measure q ≤ f) :
    Trace p q (run f p q).row := by
  induction f generalizing p q with
  | zero =>
    cases h : lastDegree q with
    | none => exact .stop h
    | some j =>
      unfold IntegerPseudoDivision.measure at enough
      rw [h] at enough
      exact False.elim (Nat.not_succ_le_zero _ enough)
  | succ f ih =>
    cases h : lastDegree q with
    | none =>
      rw [run,h]
      exact .stop h
    | some j =>
      rw [run,h]
      have le := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (euclidean_decreases p q h) enough)
      exact .hop (pseudoDivide p q) (run_cert (IntegerPseudoDivision.measure p) p q)
        (ih q (pseudoDivide p q).remainder le)

def computed (p q : List Int) : Trace p q (combine p q).row :=
  run_trace (IntegerPseudoDivision.measure q) p q (Nat.le_refl _)

def common_receipts (p q : List Int) :
    Divides (combine p q).row p × Divides (combine p q).row q :=
  common (computed p q)

def greatest_receipt {g p q : List Int} (pG : Divides g p) (qG : Divides g q) :
    Divides g (combine p q).row := greatest (computed p q) pG qG

def derivativeCommon (p : List Int) :
    DerivativeCommonFactors.Common (combine p (ListDegree.diffList p)).row p :=
  let both := common_receipts p (ListDegree.diffList p)
  ⟨both.1,both.2⟩

theorem nonunit_fixture : (combine [0,1] [-2,1]).row = [2,0] := by rfl
theorem repeated_fixture : (combine [1,-2,1] [-2,2]).row = [-2,2] := by rfl

#print axioms derivativeCommon
#print axioms nonunit_fixture
#print axioms repeated_fixture
#print axioms computed
#print axioms common_receipts
#print axioms greatest_receipt
end CoefficientPole.ActualStockGcd
