import MasonRosterShape1345
set_option autoImplicit false
namespace CoefficientPole.MasonRosterReciprocal
open StockPowerInventory (Roster)
open MasonRosterShape (actual_shape)
open IntegerVanishing (product_nonzero nonzero_factor)
open IntegerRowArithmetic (scale scale_eval scale_coeff eval_identifies)
open ListDegree (coefficients)
open PairArithmetic SignedOrderCore

structure Cross (g G r R : List Int) where
  left : Int
  right : Int
  leftLive : left≠0
  rightLive : right≠0
  common : ∀ k, left*coefficients g k= right*coefficients G k
  reduced : ∀ k, right*coefficients r k=left*coefficients R k

private theorem cancelScalar {a b c : Int} (nz : c≠0) (e : a*c=b*c) : a=b := by
  have z : (a-b)*c=0 := by
    rw [subTimes,e,Int.sub_eq_add_neg,inverse]
  have h : a-b=0 := (nonzero_factor nz).mp z
  have q := congrArg (fun x : Int=>x+b) h
  change (a-b)+b=0+b at q
  rw [Int.sub_eq_add_neg,asc,comm (-b),inverse,Int.add_zero,comm 0,Int.add_zero] at q
  exact q

/-- Cross-scale receipts for two arbitrary squarefree rosters of one source.
    The common-factor and residual rows use the same two scalars in opposite order. -/
def compare {p g r h G R H : List Int} (a : Roster p g r h) (b : Roster p G R H) :
    Cross g G r R := by
  let L := actual_shape a
  let B := actual_shape b
  let s := L.t*B.s
  let t := B.t*L.s
  refine ⟨s,t,product_nonzero L.liveT B.liveS,product_nonzero B.liveT L.liveS,?_,?_⟩
  · intro k
    have e := eval_identifies (scale s g) (scale t G) (fun x=>by
      rw [scale_eval,scale_eval]
      change (L.t*B.s)*IntegerSynthetic.eval x g=(B.t*L.s)*IntegerSynthetic.eval x G
      rw [slide, switch L.t B.s,←L.gcd x, switch B.s L.s,B.gcd x, switch L.s B.t,←slide])
      k
    exact (scale_coeff s g k).symm.trans (e.trans (scale_coeff t G k))
  · intro k
    let obs := (ActualStockGcd.derivativeCommon p).original
    have l : (L.s*obs.stock)*coefficients r k=L.t*coefficients obs.q k :=
      (scale_coeff _ _ _).symm.trans ((L.cofactor k).trans (scale_coeff _ _ _))
    have q : (B.s*obs.stock)*coefficients R k=B.t*coefficients obs.q k :=
      (scale_coeff _ _ _).symm.trans ((B.cofactor k).trans (scale_coeff _ _ _))
    apply cancelScalar obs.live
    change ((B.t*L.s)*coefficients r k)*obs.stock=((L.t*B.s)*coefficients R k)*obs.stock
    rw [slide B.t L.s,slide B.t (L.s*coefficients r k),slide L.s,
      timesComm (coefficients r k) obs.stock,←slide L.s,l,
      slide L.t B.s,slide L.t (B.s*coefficients R k),slide B.s,
      timesComm (coefficients R k) obs.stock,←slide B.s,q,
      switch B.t L.t]

#print axioms cancelScalar
#print axioms compare
end CoefficientPole.MasonRosterReciprocal
