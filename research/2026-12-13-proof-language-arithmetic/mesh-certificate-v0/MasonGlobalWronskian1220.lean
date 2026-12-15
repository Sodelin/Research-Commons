import MasonCenterAlgebra1220
import MasonCenteredWronskian
set_option autoImplicit false
namespace CoefficientPole.GlobalWronskianRow
open IntegerRowArithmetic ListDegree IntegerCenter
open IntegerHost (rules)
open PairArithmetic SignedOrderCore
open CenteredWronskian (wronskian)

def row (p q : List Int) : List Int :=
  plus (product (diffList p) q) (scale (-1) (product p (diffList q)))

private theorem negOneMul (x : Int) : (-1)*x = -x := by
  rw [timesComm (-1),timesNeg,timesComm x 1,Int.one_mul]

theorem coefficient (p q : List Int) (k : Nat) :
    coefficients (row p q) k=wronskian (coefficients p) (coefficients q) k := by
  rw [row,plus_coeff,scale_coeff,negOneMul,product_coeff,product_coeff,wronskian,Int.sub_eq_add_neg]
  exact congrArg₂' (fun x y : Int=>x + -y)
    (IntegerConvolution.congruence _ _ _ _ (diff_coeff p) (fun _=>rfl) k)
    (IntegerConvolution.congruence _ _ _ _ (fun _=>rfl) (diff_coeff q) k)
where
  congrArg₂' {x x' y y' : Int} (f : Int → Int → Int) (a : x=x') (b : y=y') : f x y=f x' y' :=
    a ▸ b ▸ rfl

/-- Reduction of the global/local Wronskian comparison to translation of
    the two ordinary derivatives; the other algebra operations are concrete. -/
theorem center_of_derivative (s : Int) (p q : List Int)
    (dp : ∀ k, centered s (diffList p) k=OrdinaryProduct.derivative rules (centered s p) k)
    (dq : ∀ k, centered s (diffList q) k=OrdinaryProduct.derivative rules (centered s q) k)
    (i : Nat) : centered s (row p q) i=wronskian (centered s p) (centered s q) i := by
  change coefficients (recenter s (row p q)) i=_
  rw [row,center_plus,center_scale,negOneMul,center_product,center_product,wronskian,Int.sub_eq_add_neg]
  have a := IntegerConvolution.congruence (centered s (diffList p)) (OrdinaryProduct.derivative rules (centered s p)) (centered s q) (centered s q) dp (fun _=>rfl) i
  have b := IntegerConvolution.congruence (centered s p) (centered s p) (centered s (diffList q)) (OrdinaryProduct.derivative rules (centered s q)) (fun _=>rfl) dq i
  exact coefficient.congrArg₂' (fun x y : Int=>x + -y) a b

#print axioms coefficient
#print axioms center_of_derivative
end CoefficientPole.GlobalWronskianRow
