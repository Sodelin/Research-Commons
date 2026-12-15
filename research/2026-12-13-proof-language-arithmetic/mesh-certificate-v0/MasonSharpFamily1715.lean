import MasonSparseSupportCheck1700
import MasonSquarefreePower1335
set_option autoImplicit false
namespace CoefficientPole.MasonSharpFamily
open ListDegree (coefficients lastDegree last_exact diffList diff_coeff)
open IntegerDegree (Degree)
open IntegerRowArithmetic (plus plus_coeff plus_eval product product_eval eval_identifies)
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open StockPolynomialPacking (Bezout)
open StockSquarefree (clean_guard)
open PairArithmetic SignedOrderCore
open MasonSparseSupportCheck (Report compute support)

abbrev X : List Int := [0,1]
abbrev A (n : Nat) := power X (n+1)
abbrev C (n : Nat) := plus (A n) [1]

private theorem xDeg : Degree (coefficients X) 1 := (last_exact _ _).mp rfl
private theorem oneDeg : Degree (coefficients [1]) 0 := (last_exact _ _).mp rfl

theorem degreeA (n : Nat) : Degree (coefficients (A n)) (n+1) := by
  have H := FiniteFactorDegrees.power_degree X 1 (n+1) xDeg
  rw [Nat.one_mul] at H
  exact H

theorem degreeC (n : Nat) : Degree (coefficients (C n)) (n+1) := by
  have eq (k : Nat) : coefficients (C n) (k+1)=coefficients (A n) (k+1) := by
    rw [plus_coeff]
    change coefficients (A n) (k+1)+0=_
    rw [Int.add_zero]
  refine ⟨?_,fun h=>(degreeA n).2 ((eq n).symm.trans h)⟩
  intro k h
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k => exact (eq k).trans ((degreeA n).1 _ h)

private theorem scalar (x s : Int) : eval x [s]=s := by
  change s+x*0=s
  rw [Int.mul_zero,Int.add_zero]

private theorem evalX (x : Int) : eval x X=x := by
  change 0+x*(1+x*0)=x
  rw [Int.mul_zero,Int.add_zero,Int.zero_add,timesComm x 1,Int.one_mul]

private theorem evalNegX (x : Int) : eval x [0,-1]= -x := by
  change 0+x*(-1+x*0)= -x
  rw [Int.mul_zero,Int.add_zero,Int.zero_add,timesNeg,timesComm x 1,Int.one_mul]

private def unitRight (p : List Int) : Bezout p [1] :=
  ⟨1,by decide,[],[1],by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval,scalar]
    change eval x p*0 + 1*1=1
    rw [Int.mul_zero,Int.zero_add,Int.one_mul]⟩

private theorem diffC (n : Nat) (x : Int) : eval x (diffList (C n))=eval x (diffList (A n)) := by
  apply FinitePolynomialPacking.eval_identical
  intro k
  rw [diff_coeff,diff_coeff]
  change Int.ofNat (k+1)*coefficients (C n) (k+1)=Int.ofNat (k+1)*coefficients (A n) (k+1)
  rw [plus_coeff]
  change Int.ofNat (k+1)*(coefficients (A n) (k+1)+0)=_
  rw [Int.add_zero]

def cBezout (n : Nat) : Bezout (C n) (diffList (C n)) := by
  let s := Int.ofNat (n+1)
  refine ⟨s,fun z=>Nat.noConfusion (Int.ofNat.inj z),[s],[0,-1],?_⟩
  apply eval_identifies
  intro x
  rw [plus_eval,product_eval,product_eval,scalar,evalNegX,diffC,StockSquarefreePower.derivative_eval]
  change eval x (C n)*s + eval x (power X n)*(s*eval x [1])*(-x)=s
  rw [scalar,timesComm s 1,Int.one_mul]
  change eval x (plus (product X (power X n)) [1])*s + eval x (power X n)*s*(-x)=s
  rw [plus_eval,product_eval,evalX,scalar,distributeLeft,Int.one_mul,timesNeg]
  rw [timesComm (eval x (power X n)*s) x,←slide x,comm ((x*eval x (power X n))*s),asc,inverse,Int.add_zero]

theorem quotientA (n : Nat)
    (D : StockQuotientDegree.Degrees (ActualStockGcd.derivativeCommon (A n)).original) :
    D.quotient=1 := by
  have E := (StockSquarefreePower.gcd_and_residual X xDeg (unitRight X) n).2
  exact Option.some.inj (((last_exact _ _).mpr D.quotientExact).symm.trans E)

theorem quotientC (n : Nat)
    (D : StockQuotientDegree.Degrees (ActualStockGcd.derivativeCommon (C n)).original) :
    D.quotient=n+1 := by
  have P : D.source=n+1 := Option.some.inj
    (((last_exact _ _).mpr D.sourceExact).symm.trans ((last_exact _ _).mpr (degreeC n)))
  have Q : D.divisor=0 := Option.some.inj (((last_exact _ _).mpr D.divisorExact).symm.trans (clean_guard (cBezout n)))
  exact ((StockQuotientDegree.quotient_sub _ D).trans (by rw [P,Q,Nat.sub_zero]))

theorem gate (n : Nat) : MasonRawAlias.Gate (A n) [1] (C n) :=
  ⟨(MasonCertificateCheck.sameRows_exact _ _).mpr (fun _=>rfl),clean_guard (unitRight _),
    n+1,0,n+1,(last_exact _ _).mpr (degreeA n),rfl,(last_exact _ _).mpr (degreeC n),Nat.zero_lt_succ n⟩

theorem sharp (n : Nat) : ∃ O : Report (A n) [1] (C n),
    compute (A n) [1] (C n)=some O ∧ O.proof.original.da.source=n+1 ∧
    O.proof.original.db.source=0 ∧ O.proof.original.dc.source=n+1 ∧ support O=n+2 := by
  obtain ⟨R,E⟩ := MasonRawRadical.exact_gate.mpr (gate n)
  let O := MasonSparseSupportCheck.augment R
  have da : O.proof.original.da.source=n+1 := Option.some.inj
    (((last_exact _ _).mpr O.proof.original.da.sourceExact).symm.trans ((last_exact _ _).mpr (degreeA n)))
  have db : O.proof.original.db.source=0 := Option.some.inj
    (((last_exact _ _).mpr O.proof.original.db.sourceExact).symm.trans ((last_exact _ _).mpr oneDeg))
  have dc : O.proof.original.dc.source=n+1 := Option.some.inj
    (((last_exact _ _).mpr O.proof.original.dc.sourceExact).symm.trans ((last_exact _ _).mpr (degreeC n)))
  refine ⟨O,?_,da,db,dc,?_⟩
  · unfold compute
    rw [E]
    rfl
  · unfold support
    rw [←MasonSparseRadicalRead.exactDegree O.actualA O.proof.original.da,
      ←MasonSparseRadicalRead.exactDegree O.actualB O.proof.original.db,
      ←MasonSparseRadicalRead.exactDegree O.actualC O.proof.original.dc]
    rw [quotientA,quotientC,StockQuotientDegree.quotient_sub _ O.proof.original.db,db,Nat.zero_sub,Nat.add_zero]
    exact Nat.add_comm _ _

#print axioms cBezout
#print axioms gate
#print axioms sharp
end CoefficientPole.MasonSharpFamily
