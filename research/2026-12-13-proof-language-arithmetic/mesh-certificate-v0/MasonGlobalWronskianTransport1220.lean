import MasonGlobalWronskian1220
import MasonCenterDerivative
set_option autoImplicit false
namespace CoefficientPole.GlobalWronskianTransport
open IntegerRowArithmetic ListDegree IntegerCenter GlobalWronskianRow CenteredWronskian
open IntegerHost (rules)
open IntegerVanishing (ExactOrder)

theorem center_global (s : Int) (p q : List Int) (k : Nat) :
    centered s (row p q) k=wronskian (centered s p) (centered s q) k := by
  apply center_of_derivative
  · intro i
    change coefficients (recenter s (diffList p)) i = _
    rw [IntegerCenterDiff.commute]
    exact diff_coeff _ _
  · intro i
    change coefficients (recenter s (diffList q)) i = _
    rw [IntegerCenterDiff.commute]
    exact diff_coeff _ _

private theorem W_right (p q r : Series Int) (e : ∀ i,q i=r i) (n : Nat) :
    wronskian p q n=wronskian p r n := by
  have a := IntegerConvolution.congruence (OrdinaryProduct.derivative rules p)
    (OrdinaryProduct.derivative rules p) q r (fun _=>rfl) e n
  have deriv (i : Nat) : OrdinaryProduct.derivative rules q i=OrdinaryProduct.derivative rules r i :=
    congrArg (fun x : Int=>Int.ofNat (i+1)*x) (e (i+1))
  have b := IntegerConvolution.congruence p p _ _ (fun _=>rfl) deriv n
  exact (congrArg (fun z : Int=>z-mul rules p (OrdinaryProduct.derivative rules q) n) a).trans
    (congrArg (fun z : Int=>mul rules (OrdinaryProduct.derivative rules p) r n-z) b)

theorem exact_global_order (s : Int) (p q t : List Int) (n : Nat)
    (a : ExactOrder (centered s p) (n+1))
    (b : IntegerSynthetic.eval s q≠0) (c : IntegerSynthetic.eval s t≠0) :
    ExactOrder (centered s (row p (product q t))) n := by
  let w := actual_product_exact s p q t n a b c
  have eq (k : Nat) := (center_global s p (product q t) k).trans
    (W_right (centered s p) (centered s (product q t))
      (mul rules (centered s q) (centered s t)) (center_product s q t) k)
  exact ⟨fun k z=>(eq k).trans (w.1 k z),fun z=>w.2 ((eq n).symm.trans z)⟩

#print axioms center_global
#print axioms exact_global_order
end CoefficientPole.GlobalWronskianTransport
