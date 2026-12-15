import MasonDerivativeConstants1325
set_option autoImplicit false
namespace CoefficientPole.DerivativeQuotient
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockPolynomialPacking (Bezout Divides)
open FinitePolynomialPacking (eval_identical)
open ListDegree (coefficients)
open IntegerDegree (Degree)
open SignedOrderCore PairArithmetic

private theorem scalar (x z : Int) : eval x [z] = z := by
  change z+x*0=z
  rw [Int.mul_zero,Int.add_zero]

private theorem mul_swap (a b c d : Int) : (a*b)*(c*d)=(a*c)*(b*d) := by
  rw [slide a,slide a,switch b c d]

def inheritBezoutClean {ga gb a b : List Int} (A : Divides ga a)
    (B : Divides gb b) (h : Bezout a b) : Bezout ga gb where
  stock := A.stock * B.stock * h.stock
  live := IntegerVanishing.product_nonzero
    (IntegerVanishing.product_nonzero A.live B.live) h.live
  u := scale B.stock (product A.q h.u)
  v := scale A.stock (product B.q h.v)
  exact := by
    apply eval_identifies
    intro x
    have ha := eval_identical _ _ A.exact x
    have hb := eval_identical _ _ B.exact x
    have hh := eval_identical _ _ h.exact x
    rw [scale_eval,product_eval] at ha hb
    rw [plus_eval,product_eval,product_eval] at hh
    rw [plus_eval,product_eval,product_eval,scale_eval,scale_eval,product_eval,product_eval]
    have h1 : eval x ga * (B.stock * (eval x A.q * eval x h.u)) =
        (A.stock * B.stock) * (eval x a * eval x h.u) := by
      rw [←slide (eval x ga),mul_swap,←ha,mul_swap]
    have h2 : eval x gb * (A.stock * (eval x B.q * eval x h.v)) =
        (A.stock * B.stock) * (eval x b * eval x h.v) := by
      rw [←slide (eval x gb),mul_swap,←hb,mul_swap,timesComm B.stock A.stock]
    rw [h1,h2,←distribute,hh,scalar,scalar]

def sourceACClean {a b c : List Int}
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (h : Bezout a b) : Bezout a c where
  stock := h.stock
  live := h.live
  u := PolynomialPowerWronskian.minusRow h.u h.v
  v := h.v
  exact := by
    apply eval_identifies
    intro x
    have he := eval_identical _ _ h.exact x
    have re : ∀ k,coefficients c k=coefficients (plus a b) k :=
      fun k => (rel k).trans (plus_coeff a b k).symm
    have ec := eval_identical _ _ re x
    rw [plus_eval] at ec
    rw [plus_eval,product_eval,product_eval] at he
    rw [plus_eval,product_eval,product_eval,PolynomialPowerWronskian.minusRow,
       plus_eval,scale_eval,ec,distribute,distributeLeft,timesComm (-1),timesNeg,
       timesComm _ 1,Int.one_mul,timesNeg]
    rw [asc,←asc (-(eval x a*eval x h.v)),comm (-(eval x a*eval x h.v)),
      inverse,comm 0,Int.add_zero]
    exact he

private theorem leTrim (m a b : Nat) (h : m+a≤m+b) : a≤b := by
  induction m with
  | zero =>
    rw [Nat.zero_add,Nat.zero_add] at h
    exact h
  | succ m ih =>
    rw [Nat.succ_add,Nat.succ_add] at h
    exact ih (Nat.le_of_succ_le_succ h)

theorem quotient_budget_live_left_clean (a b c ga gb gc : List Int) {i j u v w ar br cr dc : Nat}
    (da : Degree (coefficients a) (i+1)) (db : Degree (coefficients b) j)
    (dd : Degree (coefficients c) dc)
    (rel : ∀ k,coefficients c k=coefficients a k+coefficients b k)
    (sourceAB : Bezout a b)
    (A : DerivativeCommonFactors.Common ga a) (B : DerivativeCommonFactors.Common gb b)
    (C : DerivativeCommonFactors.Common gc c)
    (gA : Degree (coefficients ga) u) (gB : Degree (coefficients gb) v)
    (gC : Degree (coefficients gc) w)
    (qa : Degree (coefficients A.original.q) ar)
    (qb : Degree (coefficients B.original.q) br)
    (qc : Degree (coefficients C.original.q) cr) : dc < ar+br+cr := by
  have ab := inheritBezoutClean A.original B.original sourceAB
  have ac := inheritBezoutClean A.original C.original (sourceACClean rel sourceAB)
  have bc := inheritBezoutClean B.original C.original
    (sourceACClean (fun k => (rel k).trans (comm _ _)) (RationalLinearBezout.swap sourceAB))
  have bd := three_budget_live_left a b c ga gb gc da db rel sourceAB A B C
      ab (RationalLinearBezout.product_left ac bc) gA gB gC
  have aeq := degree_split A.original da gA qa
  have beq := degree_split B.original db gB qb
  have ceq := degree_split C.original dd gC qc
  have split : i+j+1=(u+v)+(ar+br) := by
    change (i+j).succ=_
    rw [←Nat.succ_add i j]
    change (i+1)+j=_
    rw [aeq,beq,Nat.add_assoc u ar,Nat.add_comm ar (v+br),
      ←Nat.add_assoc u (v+br),←Nat.add_assoc u v br,Nat.add_assoc (u+v) br,Nat.add_comm br ar]
  have pre : (u+v+w)+1≤(u+v)+(ar+br) := split ▸ Nat.succ_le_succ bd
  rw [Nat.add_assoc] at pre
  have wall := leTrim (u+v) _ _ pre
  have fin := Nat.add_le_add_right wall cr
  rw [Nat.add_right_comm w 1 cr,←ceq] at fin
  exact fin

#print axioms inheritBezoutClean
#print axioms sourceACClean
#print axioms degree_split
#print axioms RationalLinearBezout.swap
#print axioms quotient_budget_live_left_clean
end CoefficientPole.DerivativeQuotient

