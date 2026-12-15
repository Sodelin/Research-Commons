import MasonSharpDefect1725
set_option autoImplicit false
namespace CoefficientPole.MasonSharpScaled
open ListDegree (coefficients lastDegree last_exact)
open IntegerDegree (Degree)
open IntegerRowArithmetic (plus plus_coeff plus_eval product product_eval scale scale_coeff scale_eval eval_identifies)
open IntegerSynthetic (eval)
open PolynomialPowerWronskian (power)
open StockPolynomialPacking (Bezout)
open StockSquarefree (clean_guard)
open PairArithmetic SignedOrderCore
open IntegerVanishing (product_nonzero)
open MasonSparseSupportCheck (Report compute support)
open MasonSparseRadicalRead (weight exactDegree)
open MasonCompactReport (Output)

abbrev shift (F : List Int) (t v : Int) := plus (scale t F) [-v]
abbrev A (u : Int) (F : List Int) := scale u (power F 2)
abbrev B (u v : Int) (F : List Int) := scale (-u) (power (shift F 1 v) 2)
abbrev C (u v : Int) (F : List Int) := scale (u*v) (shift F 2 v)

private theorem scalar (x s : Int) : eval x [s]=s := by
  change s+x*0=s
  rw [Int.mul_zero,Int.add_zero]

private theorem evalSquare (p : List Int) (x : Int) : eval x (power p 2)=eval x p*eval x p := by
  rw [power,PolynomialPowerWronskian.timesPower_eval,scalar,timesComm _ 1,Int.one_mul,Int.pow_succ,
    Int.pow_succ,Int.pow_zero,Int.one_mul]

private theorem evalShift (F : List Int) (t v x : Int) :
    eval x (shift F t v)=t*eval x F+(-v) := by
  rw [plus_eval,scale_eval,scalar]

private theorem arithmetic (z v : Int) : v*(2*z+(-v))=z*z + -((z+(-v))*(z+(-v))) := by
  rw [distribute,switch v 2 z]
  change ((1:Int)+1)*(v*z)+v*(-v)=z*z + -((z+(-v))*(z+(-v)))
  rw [distributeLeft (1:Int) 1,Int.one_mul,distribute (z+(-v)),distributeLeft z (-v) z,distributeLeft z (-v) (-v)]
  simp only [Int.mul_neg,Int.neg_mul,Int.neg_add,Int.neg_neg]
  rw [timesComm z v]
  rw [asc (-(z*z)) (v*z),←asc (z*z) (-(z*z)),inverse,Int.zero_add,←asc (v*z) (v*z)]

theorem summed (u v : Int) (F : List Int) (k : Nat) :
    coefficients (C u v F) k=coefficients (plus (A u F) (B u v F)) k := by
  apply eval_identifies
  intro x
  rw [scale_eval,evalShift,plus_eval,scale_eval,scale_eval,evalSquare F,evalSquare (shift F 1 v),evalShift,
    Int.one_mul,Int.neg_mul,←Int.mul_neg,←distribute,slide,arithmetic]

private theorem degreeShift (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1))
    (t v : Int) (nz : t≠0) : Degree (coefficients (shift F t v)) (n+1) := by
  have D := (FiniteFactorDegrees.scale_degree t nz _ _).mpr D
  have eq (k : Nat) : coefficients (shift F t v) (k+1)=coefficients (scale t F) (k+1) := by
    rw [plus_coeff]
    change coefficients (scale t F) (k+1)+0=_
    rw [Int.add_zero]
  refine ⟨?_,fun h=>D.2 ((eq n).symm.trans h)⟩
  intro k h
  cases k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k => exact (eq k).trans (D.1 _ h)

theorem degreeA (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1))
    {u : Int} (hu : u≠0) : Degree (coefficients (A u F)) (2*(n+1)) := by
  rw [Nat.mul_comm]
  exact (FiniteFactorDegrees.scale_degree _ hu _ _).mpr (FiniteFactorDegrees.power_degree F (n+1) 2 D)

theorem degreeB (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1))
    {u v : Int} (hu : u≠0) : Degree (coefficients (B u v F)) (2*(n+1)) := by
  rw [Nat.mul_comm]
  exact (FiniteFactorDegrees.scale_degree _ (fun h=>hu (Int.neg_eq_zero.mp h)) _ _).mpr
    (FiniteFactorDegrees.power_degree _ (n+1) 2 (degreeShift F D 1 v (by decide)))

theorem degreeC (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1))
    {u v : Int} (hu : u≠0) (hv : v≠0) : Degree (coefficients (C u v F)) (n+1) :=
  (FiniteFactorDegrees.scale_degree _ (product_nonzero hu hv) _ _).mpr (degreeShift F D 2 v (by decide))

private def line (F : List Int) {v : Int} (hv : v≠0) : Bezout F (shift F 1 v) :=
  ⟨v,hv,[1],[-1],by
    apply eval_identifies
    intro x
    rw [plus_eval,product_eval,product_eval,scalar x 1,scalar x (-1),scalar x v,
      evalShift,Int.one_mul,timesComm _ 1,Int.one_mul]
    rw [timesNeg,timesComm _ 1,Int.one_mul,Int.neg_add,Int.neg_neg,←asc,inverse,Int.zero_add]⟩

def sourceBezout (F : List Int) {u v : Int} (hu : u≠0) (hv : v≠0) : Bezout (A u F) (B u v F) :=
  let D := RationalLinearBezout.power_left (line F hv) 2
  let E := RationalLinearBezout.power_left (RationalLinearBezout.swap D) 2
  let W := StockSquarefreePower.scale_right u hu E
  StockSquarefreePower.scale_right (-u) (fun h=>hu (Int.neg_eq_zero.mp h)) (RationalLinearBezout.swap W)

theorem gate (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1))
    {u v : Int} (hu : u≠0) (hv : v≠0) : MasonRawAlias.Gate (A u F) (B u v F) (C u v F) :=
  ⟨(MasonCertificateCheck.sameRows_exact _ _).mpr (summed u v F),clean_guard (sourceBezout F hu hv),
    2*(n+1),2*(n+1),n+1,(last_exact _ _).mpr (degreeA F D hu),(last_exact _ _).mpr (degreeB F D hu),
    (last_exact _ _).mpr (degreeC F D hu hv),Nat.lt_of_lt_of_le (Nat.mul_pos (by decide) (Nat.zero_lt_succ n)) (Nat.le_add_right _ _)⟩

theorem accept (F : List Int) {n : Nat} (D : Degree (coefficients F) (n+1))
    {u v : Int} (hu : u≠0) (hv : v≠0) :
    ∃ O : Report (A u F) (B u v F) (C u v F), compute (A u F) (B u v F) (C u v F)=some O ∧
      O.proof.original.da.source=2*(n+1) ∧ O.proof.original.db.source=2*(n+1) ∧ O.proof.original.dc.source=n+1 := by
  obtain ⟨R,E⟩ := MasonRawRadical.exact_gate.mpr (gate F D hu hv)
  let O := MasonSparseSupportCheck.augment R
  refine ⟨O,?_,Option.some.inj (((last_exact _ _).mpr O.proof.original.da.sourceExact).symm.trans ((last_exact _ _).mpr (degreeA F D hu))),
    Option.some.inj (((last_exact _ _).mpr O.proof.original.db.sourceExact).symm.trans ((last_exact _ _).mpr (degreeB F D hu))),
    Option.some.inj (((last_exact _ _).mpr O.proof.original.dc.sourceExact).symm.trans ((last_exact _ _).mpr (degreeC F D hu hv)))⟩
  unfold compute
  rw [E]
  rfl

private theorem scaledSquareWeight {p : List Int} {s : Int} (hs : s≠0) {U : Output p}
    (H : MasonCompactReport.compute p=some U) {V : Output (scale s (power p 2))}
    (I : MasonCompactReport.compute (scale s (power p 2))=some V) : weight V.entries=weight U.entries := by
  obtain ⟨R,P,E⟩ := MasonSparsePower.actual_power H 2 (by decide)
  let T := MasonStripScale.scaled (p:=power p 2) (q:=scale s (power p 2)) hs (scale_coeff _ _)
  rw [MasonReportAlgebra.congr_entries T I P,E,MasonSharpPullback.retagWeight]

theorem support_read {F : List Int} {u v : Int} (hu : u≠0)
    (O : Report (A u F) (B u v F) (C u v F)) {U : Output F} {V : Output (shift F 1 v)}
    (H : MasonCompactReport.compute F=some U) (I : MasonCompactReport.compute (shift F 1 v)=some V) :
    support O=weight U.entries+weight V.entries+weight O.rc.entries := by
  unfold support
  rw [scaledSquareWeight hu H O.actualA,scaledSquareWeight (fun h=>hu (Int.neg_eq_zero.mp h)) I O.actualB]

private theorem weight_bound {p : List Int} {O : Output p}
    (E : MasonCompactReport.compute p=some O) {d : Nat} (D : Degree (coefficients p) d) :
    weight O.entries≤d := by
  let R := StockQuotientDegree.derivativeDegrees p ⟨d,D.2⟩
  have src : R.source=d := Option.some.inj (((last_exact _ _).mpr R.sourceExact).symm.trans ((last_exact _ _).mpr D))
  rw [←exactDegree E R,StockQuotientDegree.quotient_sub _ R,src]
  exact Nat.sub_le _ _

abbrev loss {F : List Int} {u v : Int} (n : Nat) (O : Report (A u F) (B u v F) (C u v F))
    (V : Output (shift F 1 v)) := (n+1-weight V.entries)+(n+1-weight O.rc.entries)

theorem budget {F : List Int} {n : Nat} {u v : Int} (hu : u≠0) (hv : v≠0) (D : Degree (coefficients F) (n+1))
    (O : Report (A u F) (B u v F) (C u v F)) {U : Output F} {V : Output (shift F 1 v)}
    (H : MasonCompactReport.compute F=some U) (I : MasonCompactReport.compute (shift F 1 v)=some V) :
    support O + loss n O V = 2*(n+1)+weight U.entries := by
  rw [support_read hu O H I]
  unfold loss
  rw [Nat.two_mul]
  have Vb := weight_bound I (degreeShift F D 1 v (by decide))
  have Wb := weight_bound O.actualC (degreeC F D hu hv)
  let a := weight U.entries
  let b := weight V.entries
  let c := weight O.rc.entries
  let d := n+1
  change (a+b+c)+((d-b)+(d-c))=(d+d)+a
  have grid (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := by
    rw [Nat.add_assoc a b,Nat.add_assoc a c,←Nat.add_assoc b c,Nat.add_comm b c,Nat.add_assoc c b]
  rw [Nat.add_assoc a, Nat.add_assoc a, grid b c (d-b) (d-c),
    Nat.add_sub_of_le Vb,Nat.add_sub_of_le Wb,Nat.add_comm]

/-- The pullback is sharp exactly when the base's support degree exceeds
    the sum of the shifted branches' degree losses by one. The shifted
    branches need not be assumed squarefree. -/
theorem exact_boundary {F : List Int} {n : Nat} {u v : Int} (hu : u≠0) (hv : v≠0) (D : Degree (coefficients F) (n+1))
    (O : Report (A u F) (B u v F) (C u v F)) {U : Output F} {V : Output (shift F 1 v)}
    (H : MasonCompactReport.compute F=some U) (I : MasonCompactReport.compute (shift F 1 v)=some V) :
    support O=2*(n+1)+1 ↔ weight U.entries=loss n O V+1 := by
  have E := budget hu hv D O H I
  constructor
  · intro h
    rw [h,Nat.add_assoc] at E
    exact ((Nat.add_comm _ _).trans (Nat.add_left_cancel E)).symm
  · intro h
    rw [h,←Nat.add_assoc,Nat.add_comm (loss n O V) 1,Nat.add_assoc] at E
    exact Nat.add_right_cancel (E.trans (Nat.add_assoc _ _ _).symm)


#print axioms summed
#print axioms sourceBezout
#print axioms accept
#print axioms exact_boundary
end CoefficientPole.MasonSharpScaled
