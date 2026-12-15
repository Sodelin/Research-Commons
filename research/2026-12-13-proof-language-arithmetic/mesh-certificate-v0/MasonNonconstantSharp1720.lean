import MasonSharpFamily1715
set_option autoImplicit false
namespace CoefficientPole.MasonNonconstantSharp
open ListDegree (coefficients lastDegree last_exact diffList diff_coeff)
open IntegerDegree (Degree)
open IntegerRowArithmetic (plus plus_coeff plus_eval product product_eval scale scale_coeff scale_eval eval_identifies)
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open StockPolynomialPacking (Bezout)
open StockSquarefree (clean_guard)
open PairArithmetic SignedOrderCore
open MasonSparseSupportCheck (Report compute support)
open MasonSharpFamily (X)

abbrev F (n : Nat) := MasonSharpFamily.A n
abbrev shift (n : Nat) (t : Int) := plus (scale t (F n)) [-1]
abbrev A (n : Nat) := power (F n) 2
abbrev B0 (n : Nat) := power (shift n 1) 2
abbrev B (n : Nat) := scale (-1) (B0 n)
abbrev C (n : Nat) := shift n 2

private theorem scalar (x s : Int) : eval x [s]=s := by
  change s+x*0=s
  rw [Int.mul_zero,Int.add_zero]

private theorem evalX (x : Int) : eval x X=x := by
  change 0+x*(1+x*0)=x
  rw [Int.mul_zero,Int.add_zero,Int.zero_add,timesComm x 1,Int.one_mul]

private theorem evalNegX (x : Int) : eval x [0,-1]= -x := by
  change 0+x*(-1+x*0)= -x
  rw [Int.mul_zero,Int.add_zero,Int.zero_add,timesNeg,timesComm x 1,Int.one_mul]

private theorem powEval (p : List Int) (n : Nat) (x : Int) : eval x (power p n)=(eval x p)^n := by
  rw [power,PolynomialPowerWronskian.timesPower_eval,scalar,timesComm _ 1,Int.one_mul]

private theorem evalSquare (p : List Int) (x : Int) : eval x (power p 2)=eval x p*eval x p := by
  rw [powEval,Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]

private theorem negOne (x : Int) : (-1)*x= -x := by
  rw [timesComm (-1),timesNeg,timesComm x 1,Int.one_mul]

private theorem evalShift (n : Nat) (t x : Int) :
    eval x (shift n t)=t*eval x (F n)+(-1) := by
  rw [plus_eval,scale_eval,scalar]

theorem summed (n : Nat) (k : Nat) : coefficients (C n) k=coefficients (plus (A n) (B n)) k := by
  apply eval_identifies
  intro x
  rw [evalShift,plus_eval,scale_eval,evalSquare (F n) x,evalSquare (shift n 1) x,evalShift,Int.one_mul,negOne]
  let z := eval x (F n)
  change 2*z+(-1)=z*z + -((z+(-1))*(z+(-1)))
  rw [distribute,distributeLeft,distributeLeft,negOne z,negOne (-1),timesNeg z 1,
    timesComm z 1,Int.one_mul,Int.neg_neg]
  simp only [Int.neg_add,Int.neg_neg]
  rw [asc (-(z*z)) z,←asc (z*z) (-(z*z)),inverse,Int.zero_add,←asc z z]
  change ((1:Int)+1)*z+(-1)=(z+z)+(-1)
  rw [distributeLeft,Int.one_mul]

private theorem degreeShift (n : Nat) {t : Int} (nz : t≠0) :
    Degree (coefficients (shift n t)) (n+1) := by
  have D := (FiniteFactorDegrees.scale_degree t nz _ _).mpr (MasonSharpFamily.degreeA n)
  have eq (k : Nat) : coefficients (shift n t) (k+1)=coefficients (scale t (F n)) (k+1) := by
    rw [plus_coeff]
    change coefficients (scale t (F n)) (k+1)+0=_
    rw [Int.add_zero]
  refine ⟨?_,fun h=>D.2 ((eq n).symm.trans h)⟩
  intro k h
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k => exact (eq k).trans (D.1 _ h)

theorem degreeA (n : Nat) : Degree (coefficients (A n)) (2*(n+1)) := by
  have h := FiniteFactorDegrees.power_degree (F n) (n+1) 2 (MasonSharpFamily.degreeA n)
  rw [Nat.mul_comm] at h
  exact h

theorem degreeB0 (n : Nat) : Degree (coefficients (B0 n)) (2*(n+1)) := by
  have h := FiniteFactorDegrees.power_degree (shift n 1) (n+1) 2 (degreeShift n (by decide : (1:Int)≠0))
  rw [Nat.mul_comm] at h
  exact h

theorem degreeB (n : Nat) : Degree (coefficients (B n)) (2*(n+1)) :=
  (FiniteFactorDegrees.scale_degree _ (by decide : (-1:Int)≠0) _ _).mpr (degreeB0 n)

theorem degreeC (n : Nat) : Degree (coefficients (C n)) (n+1) :=
  degreeShift n (by decide)

private def line (n : Nat) : Bezout (F n) (shift n 1) :=
  ⟨1,by decide,[1],[-1],by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval,scalar,scalar,evalShift,Int.one_mul,timesComm _ 1,Int.one_mul]
    rw [timesNeg,timesComm _ 1,Int.one_mul,Int.neg_add,Int.neg_neg,←asc,inverse,Int.zero_add]⟩

def sourceBezout (n : Nat) : Bezout (A n) (B n) :=
  let D := RationalLinearBezout.power_left (line n) 2
  let E := RationalLinearBezout.swap (RationalLinearBezout.power_left (RationalLinearBezout.swap D) 2)
  StockSquarefreePower.scale_right (-1) (by decide) E

private theorem diffShift (n : Nat) (t x : Int) :
    eval x (diffList (shift n t))=t*eval x (diffList (F n)) := by
  rw [←scale_eval]
  apply FinitePolynomialPacking.eval_identical
  intro k
  rw [scale_coeff,diff_coeff,diff_coeff]
  change Int.ofNat (k+1)*coefficients (shift n t) (k+1)=
    t*(Int.ofNat (k+1)*coefficients (F n) (k+1))
  rw [plus_coeff]
  change Int.ofNat (k+1)*(coefficients (scale t (F n)) (k+1)+0)=_
  rw [Int.add_zero,scale_coeff,switch]

def shiftBezout (n : Nat) (t : Int) : Bezout (shift n t) (diffList (shift n t)) := by
  let s := Int.ofNat (n+1)
  refine ⟨-s,fun z=>Nat.noConfusion (Int.ofNat.inj (Int.neg_eq_zero.mp z)),[s],[0,-1],?_⟩
  apply eval_identifies
  intro x
  rw [plus_eval,product_eval,product_eval,scalar x s,scalar x (-s),evalNegX,diffShift,StockSquarefreePower.derivative_eval,evalShift]
  change (t*eval x (F n)+(-1))*s + (t*(eval x (power X n)*(s*eval x [1])))*(-x)=-s
  rw [scalar,timesComm s 1,Int.one_mul]
  change (t*eval x (product X (power X n))+(-1))*s + (t*(eval x (power X n)*s))*(-x)=-s
  rw [product_eval,evalX,distributeLeft,negOne,timesNeg]
  have E : t*(x*eval x (power X n))*s=(t*(eval x (power X n)*s))*x := by
    let z := eval x (power X n)
    change t*(x*z)*s=(t*(z*s))*x
    rw [slide t (x*z),slide t (z*s),slide x z,timesComm x (z*s)]
  rw [E,comm ((t*(eval x (power X n)*s))*x),asc,inverse,Int.add_zero]

private theorem powAdd (x : Int) (n m : Nat) : x^(n+m)=x^n*x^m := by
  induction m with
  | zero => exact ((timesComm _ 1).trans (Int.one_mul _)).symm
  | succ m ih => rw [Nat.add_succ,Int.pow_succ,Int.pow_succ x m,ih,slide]

private theorem aliasA (n : Nat) (k : Nat) :
    coefficients (A n) k=coefficients (MasonSharpFamily.A ((n+1)+n)) k := by
  apply eval_identifies
  intro x
  rw [evalSquare,powEval,powEval,←powAdd]
  rfl

theorem quotientA (n : Nat)
    (D : StockQuotientDegree.Degrees (ActualStockGcd.derivativeCommon (A n)).original) :
    D.quotient=1 := by
  let m := (n+1)+n
  let H := StockQuotientDegree.derivativeDegrees (MasonSharpFamily.A m) ⟨_,(MasonSharpFamily.degreeA m).2⟩
  have E := ActualStockGcdAlias.derivative_quotient_alias (aliasA n) ⟨_,(degreeA n).2⟩ ⟨_,(MasonSharpFamily.degreeA m).2⟩
  rw [(last_exact _ _).mpr D.quotientExact,(last_exact _ _).mpr H.quotientExact,MasonSharpFamily.quotientA m H] at E
  exact Option.some.inj E

theorem quotientB (n : Nat)
    (D : StockQuotientDegree.Degrees (ActualStockGcd.derivativeCommon (B n)).original) :
    D.quotient=n+1 := by
  let P := StockQuotientDegree.derivativeDegrees (B0 n) ⟨_,(degreeB0 n).2⟩
  let Q := StockQuotientDegree.derivativeDegrees (B n) ⟨_,(degreeB n).2⟩
  have H := ActualStockScale.quotient_scaled (by decide : (-1:Int)≠0) (scale_coeff (-1) (B0 n))
    ⟨_,(degreeB0 n).2⟩ ⟨_,(degreeB n).2⟩
  have j : P.quotient=Q.quotient := congrArg (fun k : Nat×Nat×Nat=>k.2.2) H
  have f : P.quotient=n+1 := Option.some.inj
    (((last_exact _ _).mpr P.quotientExact).symm.trans
      (StockSquarefreePower.gcd_and_residual (shift n 1) (degreeShift n (by decide)) (shiftBezout n 1) 1).2)
  have eq : D.quotient=Q.quotient := Option.some.inj
    (((last_exact _ _).mpr D.quotientExact).symm.trans ((last_exact _ _).mpr Q.quotientExact))
  exact eq.trans (j.symm.trans f)

theorem quotientC (n : Nat)
    (D : StockQuotientDegree.Degrees (ActualStockGcd.derivativeCommon (C n)).original) :
    D.quotient=n+1 := by
  have P : D.source=n+1 := Option.some.inj
    (((last_exact _ _).mpr D.sourceExact).symm.trans ((last_exact _ _).mpr (degreeC n)))
  have Q : D.divisor=0 := Option.some.inj (((last_exact _ _).mpr D.divisorExact).symm.trans (clean_guard (shiftBezout n 2)))
  rw [StockQuotientDegree.quotient_sub _ D,P,Q,Nat.sub_zero]

theorem gate (n : Nat) : MasonRawAlias.Gate (A n) (B n) (C n) :=
  ⟨(MasonCertificateCheck.sameRows_exact _ _).mpr (summed n),clean_guard (sourceBezout n),
    2*(n+1),2*(n+1),n+1,(last_exact _ _).mpr (degreeA n),(last_exact _ _).mpr (degreeB n),
    (last_exact _ _).mpr (degreeC n),Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.zero_lt_succ n)) (Nat.le_add_right _ _)⟩

theorem sharp (n : Nat) : ∃ O : Report (A n) (B n) (C n),
    compute (A n) (B n) (C n)=some O ∧ O.proof.original.da.source=2*(n+1) ∧
    O.proof.original.db.source=2*(n+1) ∧ O.proof.original.dc.source=n+1 ∧ support O=2*(n+1)+1 := by
  obtain ⟨R,E⟩ := MasonRawRadical.exact_gate.mpr (gate n)
  let O := MasonSparseSupportCheck.augment R
  refine ⟨O,?_,Option.some.inj (((last_exact _ _).mpr O.proof.original.da.sourceExact).symm.trans ((last_exact _ _).mpr (degreeA n))),
    Option.some.inj (((last_exact _ _).mpr O.proof.original.db.sourceExact).symm.trans ((last_exact _ _).mpr (degreeB n))),
    Option.some.inj (((last_exact _ _).mpr O.proof.original.dc.sourceExact).symm.trans ((last_exact _ _).mpr (degreeC n))),?_⟩
  · unfold compute
    rw [E]
    rfl
  · unfold support
    rw [←MasonSparseRadicalRead.exactDegree O.actualA O.proof.original.da,
      ←MasonSparseRadicalRead.exactDegree O.actualB O.proof.original.db,
      ←MasonSparseRadicalRead.exactDegree O.actualC O.proof.original.dc,
      quotientA,quotientB,quotientC,Nat.two_mul,Nat.add_assoc 1,Nat.add_comm 1]

#print axioms sourceBezout
#print axioms shiftBezout
#print axioms sharp
end CoefficientPole.MasonNonconstantSharp
