import MasonCenterReceipts
import OrdinaryWronskianBridge1140
set_option autoImplicit false
namespace CoefficientPole.CenteredWronskian
open IntegerCenter (centered center_head terminal_eval prefix_iff_chain)
open IntegerSynthetic (RootChain eval quotientRow rebuild rebuild_chain)
open IntegerHost (rules laws)
open IntegerVanishing (ExactOrder product_nonzero)
open OrdinaryProduct (derivative lowers_vanishing)
open PairArithmetic (asc comm inverse)

def wronskian (p q : Series Int) : Series Int :=
  fun n=>mul rules (derivative rules p) q n-mul rules p (derivative rules q) n

theorem wronskian_zero (p q : Series Int) (n : Nat) :
    wronskian p q n=0 ↔ MasonWronskian.OrdinaryBalanced rules p q n := by
  let a := mul rules (derivative rules p) q n
  let b := mul rules p (derivative rules q) n
  change a-b=0 ↔ a=b
  constructor
  · intro z
    have h := congrArg (fun t=>t+b) z
    change (a-b)+b=0+b at h
    rw [Int.sub_eq_add_neg,asc,comm (-b),inverse,Int.add_zero,comm 0,Int.add_zero] at h
    exact h
  · intro h
    rw [h,Int.sub_eq_add_neg,inverse]

theorem local_readout (s : Int) (p : List Int) (q : Series Int) (n : Nat)
    (h : RootChain (List.replicate (n+1) s) p) :
    Vanish rules (wronskian (centered s p) q) n ∧
      wronskian (centered s p) q n=
        (Int.ofNat (n+1)*eval s (quotientRow (List.replicate (n+1) s) p))*q 0 := by
  let P := centered s p
  have vp : Vanish rules P (n+1) := (prefix_iff_chain s p (n+1)).mpr h
  have vd := lowers_vanishing P n vp
  have Z₁ := zeroL vd q
  have Z₂ := zeroL vp (derivative rules q)
  constructor
  · intro k hk
    change mul rules (derivative rules P) q k-mul rules P (derivative rules q) k=0
    have l : mul rules (derivative rules P) q k=0 := Z₁ k hk
    have r : mul rules P (derivative rules q) k=0 := Z₂ k (Nat.lt_trans hk (Nat.lt_succ_self n))
    rw [l,r]
    exact PairArithmetic.diag _
  · have r : mul rules P (derivative rules q) n=0 := Z₂ n (Nat.lt_succ_self n)
    change mul rules (derivative rules P) q n-mul rules P (derivative rules q) n=_
    rw [r,IntegerVanishing.coefficient_at _ _ _ vd]
    change (Int.ofNat (n+1)*centered s p (n+1))*q 0-0=_
    rw [Int.sub_eq_add_neg,Int.neg_zero,Int.add_zero,terminal_eval]

theorem actual_product (s : Int) (p q t : List Int) (n : Nat)
    (h : RootChain (List.replicate (n+1) s) p) :
    Vanish rules (wronskian (centered s p) (mul rules (centered s q) (centered s t))) n ∧
    wronskian (centered s p) (mul rules (centered s q) (centered s t)) n=
      (Int.ofNat (n+1)*eval s (quotientRow (List.replicate (n+1) s) p))*(eval s q*eval s t) := by
  have w := local_readout s p (mul rules (centered s q) (centered s t)) n h
  have e : mul rules (centered s q) (centered s t) 0=eval s q*eval s t :=
    (congrArg (fun a=>a*centered s t 0) (center_head s q)).trans
      (congrArg (fun b=>eval s q*b) (center_head s t))
  exact ⟨w.1,w.2.trans (congrArg (fun z=>(Int.ofNat (n+1)*eval s (quotientRow (List.replicate (n+1) s) p))*z) e)⟩

theorem actual_product_exact (s : Int) (p q t : List Int) (n : Nat)
    (h : ExactOrder (centered s p) (n+1)) (q0 : eval s q≠0) (t0 : eval s t≠0) :
    ExactOrder (wronskian (centered s p) (mul rules (centered s q) (centered s t))) n := by
  have hp := (IntegerCenter.first_iff_terminal s p (n+1)).mp h
  have w := actual_product s p q t n hp.1
  exact ⟨w.1,fun z=>product_nonzero (IntegerDegree.weight_nonzero n hp.2)
    (product_nonzero q0 t0) (w.2.symm.trans z)⟩

theorem one_split (s : Int) (q p t : List Int) :
    wronskian (centered s (rebuild s 0 q)) (mul rules (centered s p) (centered s t)) 0=
      eval s q*(eval s p*eval s t) := by
  have h : RootChain (List.replicate 1 s) (rebuild s 0 q) := rebuild_chain [s] q
  have w := (actual_product s (rebuild s 0 q) p t 0 h).2
  have eq : quotientRow (List.replicate (0+1) s) (rebuild s 0 q)=q :=
    IntegerSynthetic.rebuild_chain_terminal [s] q
  rw [eq] at w
  change wronskian (centered s (rebuild s 0 q)) (mul rules (centered s p) (centered s t)) 0=
    (1:Int)*eval s q*(eval s p*eval s t) at w
  rw [Int.one_mul] at w
  exact w

#print axioms wronskian_zero
#print axioms local_readout
#print axioms actual_product
#print axioms actual_product_exact
#print axioms one_split
end CoefficientPole.CenteredWronskian

