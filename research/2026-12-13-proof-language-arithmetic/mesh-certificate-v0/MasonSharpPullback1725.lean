import MasonNonconstantSharp1720
import MasonSparsePower1550
import MasonReportAlgebra1630
set_option autoImplicit false
namespace CoefficientPole.MasonSharpPullback
open ListDegree (coefficients lastDegree last_exact)
open IntegerDegree (Degree)
open IntegerRowArithmetic (plus plus_coeff plus_eval product product_eval scale scale_coeff scale_eval eval_identifies)
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open StockPolynomialPacking (Bezout)
open StockSquarefree (clean_guard Squarefree)
open PairArithmetic SignedOrderCore
open MasonSparseSupportCheck (Report compute support)
open MasonSparseRadicalRead (weight)
open MasonCompactReport (Output)
open StockSparseBasis (Entry)

abbrev shift (F : List Int) (t : Int) := plus (scale t F) [-1]
abbrev A (F : List Int) := power F 2
abbrev B0 (F : List Int) := power (shift F 1) 2
abbrev B (F : List Int) := scale (-1) (B0 F)
abbrev C (F : List Int) := shift F 2

private theorem scalar (x s : Int) : eval x [s]=s := by
  change s+x*0=s
  rw [Int.mul_zero,Int.add_zero]

private theorem powEval (p : List Int) (n : Nat) (x : Int) : eval x (power p n)=(eval x p)^n := by
  rw [power,PolynomialPowerWronskian.timesPower_eval,scalar,timesComm _ 1,Int.one_mul]

private theorem evalSquare (p : List Int) (x : Int) : eval x (power p 2)=eval x p*eval x p := by
  rw [powEval,Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]

private theorem negOne (x : Int) : (-1)*x= -x := by
  rw [timesComm (-1),timesNeg,timesComm x 1,Int.one_mul]

private theorem evalShift (F : List Int) (t x : Int) :
    eval x (shift F t)=t*eval x F+(-1) := by
  rw [plus_eval,scale_eval,scalar]

theorem summed (F : List Int) (k : Nat) : coefficients (C F) k=coefficients (plus (A F) (B F)) k := by
  apply eval_identifies
  intro x
  rw [evalShift,plus_eval,scale_eval,evalSquare F x,evalSquare (shift F 1) x,evalShift,Int.one_mul,negOne]
  let z := eval x F
  change 2*z+(-1)=z*z + -((z+(-1))*(z+(-1)))
  rw [distribute,distributeLeft,distributeLeft,negOne z,negOne (-1),timesNeg z 1,
    timesComm z 1,Int.one_mul,Int.neg_neg]
  simp only [Int.neg_add,Int.neg_neg]
  rw [asc (-(z*z)) z,←asc (z*z) (-(z*z)),inverse,Int.zero_add,←asc z z]
  change ((1:Int)+1)*z+(-1)=(z+z)+(-1)
  rw [distributeLeft,Int.one_mul]

private theorem degreeShift (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1)) {t : Int} (nz : t≠0) :
    Degree (coefficients (shift F t)) (n+1) := by
  have D := (FiniteFactorDegrees.scale_degree t nz _ _).mpr D
  have eq (k : Nat) : coefficients (shift F t) (k+1)=coefficients (scale t F) (k+1) := by
    rw [plus_coeff]
    change coefficients (scale t F) (k+1)+0=_
    rw [Int.add_zero]
  refine ⟨?_,fun h=>D.2 ((eq n).symm.trans h)⟩
  intro k h
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k => exact (eq k).trans (D.1 _ h)

theorem degreeA (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1)) : Degree (coefficients (A F)) (2*(n+1)) := by
  have h := FiniteFactorDegrees.power_degree F (n+1) 2 D
  rw [Nat.mul_comm] at h
  exact h

theorem degreeB0 (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1)) : Degree (coefficients (B0 F)) (2*(n+1)) := by
  have h := FiniteFactorDegrees.power_degree (shift F 1) (n+1) 2 (degreeShift F D (by decide : (1:Int)≠0))
  rw [Nat.mul_comm] at h
  exact h

theorem degreeB (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1)) : Degree (coefficients (B F)) (2*(n+1)) :=
  (FiniteFactorDegrees.scale_degree _ (by decide : (-1:Int)≠0) _ _).mpr (degreeB0 F D)

theorem degreeC (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1)) : Degree (coefficients (C F)) (n+1) :=
  degreeShift F D (by decide)

private def line (F : List Int) : Bezout F (shift F 1) :=
  ⟨1,by decide,[1],[-1],by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval,scalar,scalar,evalShift,Int.one_mul,timesComm _ 1,Int.one_mul]
    rw [timesNeg,timesComm _ 1,Int.one_mul,Int.neg_add,Int.neg_neg,←asc,inverse,Int.zero_add]⟩

def sourceBezout (F : List Int) : Bezout (A F) (B F) :=
  let D := RationalLinearBezout.power_left (line F) 2
  let E := RationalLinearBezout.swap (RationalLinearBezout.power_left (RationalLinearBezout.swap D) 2)
  StockSquarefreePower.scale_right (-1) (by decide) E


theorem gate (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1)) :
    MasonRawAlias.Gate (A F) (B F) (C F) :=
  ⟨(MasonCertificateCheck.sameRows_exact _ _).mpr (summed F),clean_guard (sourceBezout F),
    2*(n+1),2*(n+1),n+1,(last_exact _ _).mpr (degreeA F D),(last_exact _ _).mpr (degreeB F D),
    (last_exact _ _).mpr (degreeC F D),Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.zero_lt_succ n)) (Nat.le_add_right _ _)⟩

theorem accept (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1)) :
    ∃ O : Report (A F) (B F) (C F), compute (A F) (B F) (C F)=some O ∧
      O.proof.original.da.source=2*(n+1) ∧ O.proof.original.db.source=2*(n+1) ∧ O.proof.original.dc.source=n+1 := by
  obtain ⟨R,E⟩ := MasonRawRadical.exact_gate.mpr (gate F D)
  let O := MasonSparseSupportCheck.augment R
  refine ⟨O,?_,Option.some.inj (((last_exact _ _).mpr O.proof.original.da.sourceExact).symm.trans ((last_exact _ _).mpr (degreeA F D))),
    Option.some.inj (((last_exact _ _).mpr O.proof.original.db.sourceExact).symm.trans ((last_exact _ _).mpr (degreeB F D))),
    Option.some.inj (((last_exact _ _).mpr O.proof.original.dc.sourceExact).symm.trans ((last_exact _ _).mpr (degreeC F D)))⟩
  unfold compute
  rw [E]
  rfl

theorem retagWeight (m : Nat) (es : List Entry) : weight (MasonSparsePower.retag m es)=weight es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    exact congrArg (((lastDegree e.2).getD 0)+·) ih

private theorem aEntries {F : List Int} (O : Report (A F) (B F) (C F))
    {U : Output F} (H : MasonCompactReport.compute F=some U) :
    O.ra.entries = MasonSparsePower.retag 2 U.entries := by
  obtain ⟨R,P,E⟩ := MasonSparsePower.actual_power H 2 (by decide)
  exact (congrArg Output.entries (Option.some.inj (O.actualA.symm.trans P))).trans E

private theorem bEntries {F : List Int} (O : Report (A F) (B F) (C F))
    {U : Output (shift F 1)} (H : MasonCompactReport.compute (shift F 1)=some U) :
    O.rb.entries = MasonSparsePower.retag 2 U.entries := by
  obtain ⟨R,P,E⟩ := MasonSparsePower.actual_power H 2 (by decide)
  let T := MasonStripScale.scaled (p:=B0 F) (q:=B F) (by decide : (-1:Int)≠0) (scale_coeff _ _)
  exact (MasonReportAlgebra.congr_entries T O.actualB P).trans E

theorem support_read {F : List Int} (O : Report (A F) (B F) (C F))
    {U : Output F} {V : Output (shift F 1)}
    (H : MasonCompactReport.compute F=some U) (I : MasonCompactReport.compute (shift F 1)=some V) :
    support O=weight U.entries+weight V.entries+weight O.rc.entries := by
  unfold support
  rw [aEntries O H,bEntries O I,retagWeight,retagWeight]

theorem sharp_iff_read {F : List Int} {n : Nat} (O : Report (A F) (B F) (C F))
    {U : Output F} {V : Output (shift F 1)}
    (H : MasonCompactReport.compute F=some U) (I : MasonCompactReport.compute (shift F 1)=some V) :
    support O=2*(n+1)+1 ↔ weight U.entries+weight V.entries+weight O.rc.entries=2*(n+1)+1 := by
  rw [support_read O H I]

private theorem squarefreeWeight {p : List Int} {n : Nat} {O : Output p}
    (H : MasonCompactReport.compute p=some O) (D : Degree (coefficients p) n) (S : Squarefree p) :
    weight O.entries=n := by
  let P := StockQuotientDegree.derivativeDegrees p ⟨n,D.2⟩
  have eq : P.source=n := Option.some.inj (((last_exact _ _).mpr P.sourceExact).symm.trans ((last_exact _ _).mpr D))
  have v : P.divisor=0 := Option.some.inj (((last_exact _ _).mpr P.divisorExact).symm.trans S)
  rw [←MasonSparseRadicalRead.exactDegree H P,StockQuotientDegree.quotient_sub _ P,eq,v,Nat.sub_zero]

theorem sharp_iff_base {F : List Int} {n : Nat} (D : Degree (coefficients F) (n+1))
    (O : Report (A F) (B F) (C F)) (S : Squarefree (shift F 1)) (T : Squarefree (C F))
    {U : Output F} {V : Output (shift F 1)}
    (H : MasonCompactReport.compute F=some U) (I : MasonCompactReport.compute (shift F 1)=some V) :
    support O=2*(n+1)+1 ↔ weight U.entries=1 := by
  rw [support_read O H I,squarefreeWeight I (degreeShift F D (by decide)) S,
    squarefreeWeight O.actualC (degreeC F D) T,Nat.add_assoc,Nat.two_mul,Nat.add_comm ((n+1)+(n+1)) 1]
  exact ⟨Nat.add_right_cancel,fun E=>congrArg (·+((n+1)+(n+1))) E⟩

#print axioms gate
#print axioms accept
#print axioms support_read
#print axioms sharp_iff_base
end CoefficientPole.MasonSharpPullback
