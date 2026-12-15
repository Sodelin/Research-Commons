import MasonSparsePower1550
set_option autoImplicit false
namespace CoefficientPole.MasonSignedPower
open StockSparseBasis (taggedProduct)
open MasonSignedContentReadout (signed)
open MasonSparsePower (retag actual_power eval_retag)
open PolynomialPowerWronskian (power)
open IntegerSynthetic (eval)
open ListDegree (coefficients)
open IntegerRowArithmetic (scale scale_coeff product_eval eval_identifies)
open IntegerVanishing (nonzero_factor)
open PairArithmetic SignedOrderCore

private theorem pow_eval (p : List Int) (m : Nat) (x : Int) :
    eval x (power p m)=(eval x p)^m := by
  induction m with
  | zero =>
    change 1+x*0=1
    rw [Int.mul_zero,Int.add_zero]
  | succ m ih =>
    change eval x (IntegerRowArithmetic.product p (power p m))=_
    rw [product_eval,ih,Int.pow_succ,timesComm]

private theorem unit_pow (m : Nat) : (1:Int)^m=1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Int.pow_succ,ih,Int.one_mul]

private theorem cancel {a b z : Int} (nz : z≠0) (h : a*z=b*z) : a=b := by
  have f : (a-b)*z=0 := by rw [subTimes,h,Int.sub_eq_add_neg,inverse]
  have e := congrArg (fun x : Int=>x+b) ((nonzero_factor nz).mp f)
  change (a-b)+b=0+b at e
  rw [Int.sub_eq_add_neg,asc,comm (-b),inverse,Int.add_zero,comm 0,Int.add_zero] at e
  exact e

theorem signed_power {p : List Int} {O : MasonCompactReport.Output p}
    (h : MasonCompactReport.compute p=some O) (m : Nat) :
    signed (power p m)=(signed p)^m := by
  cases m with
  | zero => rfl
  | succ m =>
    let A := taggedProduct O.entries
    have l : signed p ≠ 0 := by
      obtain ⟨j,z⟩ := MasonCompactDomain.source_live h
      intro e
      have E := O.identity j
      rw [scale_coeff,e,zeroTimes] at E
      exact z E
    let H : MasonStripScale.Rel p A :=
      ⟨1,signed p,by decide,l,fun k=>(Int.one_mul _).trans
        ((O.identity k).trans (scale_coeff _ _ _))⟩
    let W := MasonBasisRestock.powerRel H (m+1)
    have w (k : Nat) : coefficients (power p (m+1)) k =
        (signed p)^(m+1)*coefficients (power A (m+1)) k := by
      have e := W.eq k
      change (1:Int)^(m+1)*coefficients (power p (m+1)) k =
        (signed p)^(m+1)*coefficients (power A (m+1)) k at e
      rw [unit_pow,Int.one_mul] at e
      exact e
    obtain ⟨R,e,rows⟩ := actual_power h (m+1) (Nat.zero_lt_succ m)
    have alias : ∀ k,coefficients (power A (m+1)) k=coefficients (taggedProduct R.entries) k := by
      apply eval_identifies
      intro x
      rw [pow_eval,rows,eval_retag]
    obtain ⟨j,b⟩ := MasonCompactDomain.source_live e
    have bR : coefficients (taggedProduct R.entries) j≠0 := by
      intro z
      exact b ((R.identity j).trans ((scale_coeff _ _ _).trans
        ((congrArg (signed (power p (m+1))*·) z).trans (Int.mul_zero _))))
    apply cancel bR
    calc
      _ = coefficients (power p (m+1)) j := ((R.identity j).trans (scale_coeff _ _ _)).symm
      _ = _ := (w j).trans (congrArg ((signed p)^(m+1)*·) (alias j))

theorem signed_zero_power (p : List Int) : signed (power p 0)=1 := rfl

#print axioms signed_power
#print axioms signed_zero_power
end CoefficientPole.MasonSignedPower
