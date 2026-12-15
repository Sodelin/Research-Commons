import MasonSharpScaled1730
set_option autoImplicit false
namespace CoefficientPole.MasonRationalStockABC
open ListDegree (coefficients)
open IntegerDegree (Degree)
open IntegerRowArithmetic (plus plus_eval product product_eval scale scale_eval scale_coeff eval_identifies)
open IntegerSynthetic (eval)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)
open MasonSparseSupportCheck (Report compute support)
open MasonStripScale (Rel flip)

structure Pres where
  num : List Int
  shift : Int
  stock : Int
  stockLive : stock≠0
  shiftLive : shift≠0

/-- Equality of a rational polynomial and rational shift encoded over
    possibly different common integer denominators. -/
structure Same (P Q : Pres) where
  coeff : ∀ k,Q.stock*coefficients P.num k=P.stock*coefficients Q.num k
  shift : Q.stock*P.shift=P.stock*Q.shift

abbrev A (P : Pres) := MasonSharpScaled.A 1 P.num
abbrev B (P : Pres) := MasonSharpScaled.B 1 P.shift P.num
abbrev C (P : Pres) := MasonSharpScaled.C 1 P.shift P.num
abbrev den (P : Pres) : Int := P.stock*P.stock
abbrev shiftRow (P : Pres) (t : Int) := MasonSharpScaled.shift P.num t P.shift

theorem den_live (P : Pres) : den P≠0 := product_nonzero P.stockLive P.stockLive

theorem exact_sum (P : Pres) (k : Nat) :
    coefficients (C P) k=coefficients (A P) k+coefficients (B P) k :=
  (MasonSharpScaled.summed 1 P.shift P.num k).trans (IntegerRowArithmetic.plus_coeff _ _ _)

theorem accept (P : Pres) {n : Nat} (D : Degree (coefficients P.num) (n+1)) :
    ∃ O : Report (A P) (B P) (C P), compute (A P) (B P) (C P)=some O ∧
      O.proof.original.da.source=2*(n+1) ∧ O.proof.original.db.source=2*(n+1) ∧
      O.proof.original.dc.source=n+1 :=
  MasonSharpScaled.accept P.num D (by decide : (1:Int)≠0) P.shiftLive

private theorem scalar (x s : Int) : eval x [s]=s := by
  change s+x*0=s
  rw [Int.mul_zero,Int.add_zero]

private theorem square (p : List Int) (x : Int) :
    eval x (PolynomialPowerWronskian.power p 2)=eval x p*eval x p := by
  rw [PolynomialPowerWronskian.power,PolynomialPowerWronskian.timesPower_eval,
    scalar,timesComm _ 1,Int.one_mul,Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]

private theorem grid (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

private theorem eval_stock {P Q : Pres} (E : Same P Q) (x : Int) :
    Q.stock*eval x P.num=P.stock*eval x Q.num := by
  have H := FinitePolynomialPacking.eval_identical
    (scale Q.stock P.num) (scale P.stock Q.num)
    (fun k=>(scale_coeff _ _ _).trans ((E.coeff k).trans (scale_coeff _ _ _).symm)) x
  rw [scale_eval,scale_eval] at H
  exact H

private theorem eval_shift {P Q : Pres} (E : Same P Q) (x t : Int) :
    Q.stock*eval x (shiftRow P t)=P.stock*eval x (shiftRow Q t) := by
  unfold shiftRow MasonSharpScaled.shift
  rw [plus_eval,plus_eval,scale_eval,scale_eval,scalar x (-P.shift),scalar x (-Q.shift),
    distribute,distribute,switch Q.stock t,switch P.stock t,timesNeg,timesNeg,eval_stock E,E.shift]

private theorem a_stock {P Q : Pres} (E : Same P Q) (x : Int) :
    den Q*eval x (A P)=den P*eval x (A Q) := by
  unfold den A MasonSharpScaled.A
  rw [scale_eval,scale_eval,Int.one_mul,Int.one_mul,square,square,
    grid Q.stock Q.stock (eval x P.num) (eval x P.num),
    grid P.stock P.stock (eval x Q.num) (eval x Q.num),eval_stock E]

private theorem b_stock {P Q : Pres} (E : Same P Q) (x : Int) :
    den Q*eval x (B P)=den P*eval x (B Q) := by
  unfold den B MasonSharpScaled.B
  rw [scale_eval,scale_eval,square,square]
  change Q.stock*Q.stock*((-1)*(eval x (shiftRow P 1)*eval x (shiftRow P 1))) =
    P.stock*P.stock*((-1)*(eval x (shiftRow Q 1)*eval x (shiftRow Q 1)))
  rw [switch (Q.stock*Q.stock) (-1),switch (P.stock*P.stock) (-1),
    grid Q.stock Q.stock (eval x (shiftRow P 1)) (eval x (shiftRow P 1)),
    grid P.stock P.stock (eval x (shiftRow Q 1)) (eval x (shiftRow Q 1)),eval_shift E]

private theorem c_stock {P Q : Pres} (E : Same P Q) (x : Int) :
    den Q*eval x (C P)=den P*eval x (C Q) := by
  unfold den C MasonSharpScaled.C
  rw [scale_eval,scale_eval,Int.one_mul,Int.one_mul]
  change Q.stock*Q.stock*(P.shift*eval x (shiftRow P 2))=P.stock*P.stock*(Q.shift*eval x (shiftRow Q 2))
  rw [grid Q.stock Q.stock P.shift (eval x (shiftRow P 2)),
    grid P.stock P.stock Q.shift (eval x (shiftRow Q 2)),E.shift,eval_shift E]

private theorem coeff_of_eval {u v : Int} {p q : List Int}
    (E : ∀ x,u*eval x p=v*eval x q) (k : Nat) :
    u*coefficients p k=v*coefficients q k :=
  (scale_coeff _ _ _).symm.trans ((eval_identifies (scale u p) (scale v q) (fun x=>by
    rw [scale_eval,scale_eval,E]) k).trans (scale_coeff _ _ _))

/-- These are equalities of the THREE rational readouts: second square
    denominator times first numerator equals the reverse at every cell. -/
def crossA {P Q : Pres} (E : Same P Q) : Rel (A P) (A Q) :=
  ⟨den Q,den P,den_live Q,den_live P,coeff_of_eval (a_stock E)⟩
def crossB {P Q : Pres} (E : Same P Q) : Rel (B P) (B Q) :=
  ⟨den Q,den P,den_live Q,den_live P,coeff_of_eval (b_stock E)⟩
def crossC {P Q : Pres} (E : Same P Q) : Rel (C P) (C Q) :=
  ⟨den Q,den P,den_live Q,den_live P,coeff_of_eval (c_stock E)⟩

theorem degree_same {P Q : Pres} (E : Same P Q) {n : Nat} (D : Degree (coefficients P.num) n) :
    Degree (coefficients Q.num) n := by
  constructor
  · intro k h
    have t := E.coeff k
    rw [D.1 k h,Int.mul_zero] at t
    exact (IntegerVanishing.nonzero_factor P.stockLive).mp ((timesComm _ _).trans t.symm)
  · intro z
    have f := E.coeff n
    rw [z,Int.mul_zero] at f
    exact product_nonzero Q.stockLive D.2 f

theorem same_reports {P Q : Pres} (E : Same P Q)
    (U : Report (A P) (B P) (C P)) (V : Report (A Q) (B Q) (C Q)) :
    U.ra.entries=V.ra.entries ∧ U.rb.entries=V.rb.entries ∧ U.rc.entries=V.rc.entries :=
  ⟨MasonReportAlgebra.congr_entries (flip (crossA E)) U.actualA V.actualA,
   MasonReportAlgebra.congr_entries (flip (crossB E)) U.actualB V.actualB,
   MasonReportAlgebra.congr_entries (flip (crossC E)) U.actualC V.actualC⟩

theorem same_support {P Q : Pres} (E : Same P Q)
    (U : Report (A P) (B P) (C P)) (V : Report (A Q) (B Q) (C Q)) :
    support U=support V := by
  obtain ⟨a,b,c⟩ := same_reports E U V
  unfold support
  rw [a,b,c]

#print axioms accept
#print axioms crossA
#print axioms crossB
#print axioms crossC
#print axioms degree_same
#print axioms same_support
end CoefficientPole.MasonRationalStockABC
