import MasonGlobalBudget1225
set_option autoImplicit false
namespace CoefficientPole.WronskianOwnerOrder
open IntegerSynthetic IntegerCenter
open IntegerHost (rules)
open IntegerVanishing (ExactOrder product_nonzero)
open GlobalWronskianRow GlobalWronskianTransport
open CenteredWronskian
open PairArithmetic

theorem left_order (s : Int) (p q : List Int) (n : Nat)
    (h : ExactOrder (centered s p) (n+1)) (q0 : eval s q≠0) :
    ExactOrder (centered s (row p q)) n := by
  have hp := (first_iff_terminal s p (n+1)).mp h
  let w := local_readout s p (centered s q) n hp.1
  have nz : centered s q 0≠0 := fun z=>q0 ((center_head s q).symm.trans z)
  exact ⟨fun k e=>(center_global s p q k).trans (w.1 k e),
    fun z=>product_nonzero (IntegerDegree.weight_nonzero n hp.2) nz
      (w.2.symm.trans ((center_global s p q n).symm.trans z))⟩

private theorem negSub (x y : Int) : -(x-y)=y-x := by
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,flipSum,Int.neg_neg,comm (-x)]

theorem wronskian_flip (p q : Series Int) (k : Nat) :
    wronskian p q k = -(wronskian q p k) := by
  unfold wronskian
  rw [negSub]
  have a : mul rules (OrdinaryProduct.derivative rules p) q k=
      mul rules q (OrdinaryProduct.derivative rules p) k :=
    IntegerConvolution.commutative _ _ _
  have b : mul rules p (OrdinaryProduct.derivative rules q) k=
      mul rules (OrdinaryProduct.derivative rules q) p k :=
    IntegerConvolution.commutative _ _ _
  exact (congrArg (fun t=>t-mul rules p (OrdinaryProduct.derivative rules q) k) a).trans
    (congrArg (fun t=>mul rules q (OrdinaryProduct.derivative rules p) k-t) b)

theorem right_order (s : Int) (p q : List Int) (n : Nat)
    (h : ExactOrder (centered s q) (n+1)) (p0 : eval s p≠0) :
    ExactOrder (centered s (row p q)) n := by
  let w := left_order s q p n h p0
  have hz (k : Nat) : centered s (row p q) k = - centered s (row q p) k :=
    (center_global s p q k).trans ((wronskian_flip _ _ k).trans
      (congrArg Neg.neg (center_global s q p k).symm))
  refine ⟨fun k e=>(hz k).trans (congrArg Neg.neg (w.1 k e)),?_⟩
  intro z
  have t := congrArg Neg.neg ((hz n).symm.trans z)
  rw [Int.neg_neg,Int.neg_zero] at t
  exact w.2 t

#print axioms left_order
#print axioms wronskian_flip
#print axioms right_order
end CoefficientPole.WronskianOwnerOrder
