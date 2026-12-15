import MasonRawScale1340
set_option autoImplicit false
namespace CoefficientPole.MasonScaleRigidity
open PairArithmetic SignedOrderCore
open ListDegree (coefficients diffList diff_coeff last_exact)
open IntegerSynthetic (eval)
open IntegerRowArithmetic (plus scale plus_coeff scale_coeff plus_eval scale_eval eval_identifies)
open IntegerVanishing (product_nonzero nonzero_factor)
open ActualStockScale (Scaled)
open GlobalWronskianRow (row)

private theorem neg_of_sum {a b : Int} (h : a+b=0) : a = -b := by
  have e := congrArg (fun x : Int=>x+(-b)) h
  change (a+b)+(-b)=0+(-b) at e
  rw [asc,inverse,Int.add_zero,comm 0,Int.add_zero] at e
  exact e

private theorem neg_left (a b : Int) : (-a)*b=-(a*b) := by
  rw [timesComm (-a) b,timesNeg,timesComm b a]

private theorem subSelf (a : Int) : a-a=0 := Int.sub_eq_add_neg.trans (inverse _)

private theorem eliminate (x y dx dy l r : Int) (h : l*x+r*y=0) (d : l*dx+r*dy=0) :
    l*(dx*y-x*dy)=0 := by
  rw [timesComm l,subTimes,timesComm (dx*y) l,timesComm (x*dy) l,
    ←slide l dx,←slide l x,neg_of_sum d,neg_of_sum h,neg_left,neg_left,
    slide r dy,slide r y,timesComm dy y]
  exact subSelf _

private theorem evalLinear {p q : List Int} {l r : Int}
    (h : ∀ k, l*coefficients p k+r*coefficients q k=0) (x : Int) :
    l*eval x p+r*eval x q=0 := by
  have b (k : Nat) : coefficients (plus (scale l p) (scale r q)) k = coefficients [] k := by
    rw [plus_coeff,scale_coeff,scale_coeff]; exact h k
  have e := FinitePolynomialPacking.eval_identical _ _ b x
  rw [plus_eval,scale_eval,scale_eval] at e
  exact e

theorem independent {p q : List Int} {l r : Int}
    (W : IntegerPseudoEuclid.Live (row p q))
    (hq : IntegerPseudoEuclid.Live q)
    (h : ∀ k, l*coefficients p k+r*coefficients q k=0) : l=0 ∧ r=0 := by
  have hd (k : Nat) : l*coefficients (diffList p) k+r*coefficients (diffList q) k=0 := by
    rw [diff_coeff,diff_coeff]
    change l*(Int.ofNat (k+1)*coefficients p (k+1))+r*(Int.ofNat (k+1)*coefficients q (k+1))=0
    rw [switch l, switch r,←distribute,h,Int.mul_zero]
  have e (x : Int) : l*eval x (row p q)=0 := by
    rw [StockWronskianNonzero.row_eval]
    exact eliminate _ _ _ _ _ _ (evalLinear h x) (evalLinear hd x)
  have lz : l=0 := by
    by_cases nz : l=0
    · exact nz
    · obtain ⟨k,nk⟩ := W
      have WZ (x : Int) : eval x (row p q) = eval x [] :=
        (nonzero_factor nz).mp ((timesComm _ _).trans (e x))
      exact False.elim (nk (eval_identifies _ _ WZ k))
  obtain ⟨k,nk⟩ := hq
  have R := h k
  rw [lz,zeroTimes,comm 0,Int.add_zero] at R
  exact ⟨lz,(nonzero_factor nk).mp R⟩

theorem raw_rigid {a b c a' b' c' : List Int} {s t u : Int}
    {o : MasonRawAllDegreesClean.Output a b c}
    (ok : MasonRawAllDegreesClean.check a b c = some o)
    (A : Scaled s a a') (B : Scaled t b b') (C : Scaled u c c') (hs : MasonRawScale.Sum a' b' c') :
    s=u ∧ t=u := by
  have pos : 0 < o.da.source+o.db.source := by
    obtain ⟨_,_,i,j,k,di,dj,dk,h⟩ := MasonRawAlias.sound ok
    have e := Option.some.inj (((last_exact a _).mpr o.da.sourceExact).symm.trans di)
    have f := Option.some.inj (((last_exact b _).mpr o.db.sourceExact).symm.trans dj)
    rw [e,f]; exact h
  have W := MasonAllQuotientDegrees.live_either o.da.sourceExact o.db.sourceExact o.guarded pos
  have lin (k : Nat) : (s-u)*coefficients a k+(t-u)*coefficients b k=0 := by
    have f := hs k
    rw [A,B,C,o.summed,distribute] at f
    rw [subTimes,subTimes,subJoin,←f,subSelf]
  have q := independent W ⟨_,o.db.sourceExact.2⟩ lin
  have zer {a b : Int} (z : a-b=0) : a=b :=
    (neg_of_sum (Int.sub_eq_add_neg.symm.trans z)).trans (Int.neg_neg b)
  exact ⟨zer q.1,zer q.2⟩

#print axioms neg_of_sum
#print axioms eliminate
#print axioms evalLinear
#print axioms independent
#print axioms raw_rigid
end CoefficientPole.MasonScaleRigidity
