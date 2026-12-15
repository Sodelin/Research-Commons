import MasonRawEuclid1320
import MasonDerivativeConstantsClean1325
set_option autoImplicit false
namespace CoefficientPole.MasonCoprimeGuardClean
open IntegerPseudoEuclid (combine constant_bezout combine_live Live)
open ListDegree (lastDegree last_exact last_spec coefficients)
open IntegerSynthetic (eval)
open IntegerRowArithmetic
open StockPolynomialPacking (Bezout Divides stock_degree_budget)
open FinitePolynomialPacking (eval_identical)

def toStockConstant {g : List Int} (h : Bezout g g) : Divides g [h.stock] where
  stock := 1
  live := by intro a; cases a
  q := plus h.u h.v
  exact := by
    apply eval_identifies
    intro x
    have e := eval_identical _ _ h.exact x
    rw [plus_eval,product_eval,product_eval] at e
    rw [scale_eval,Int.one_mul,product_eval,plus_eval,PairArithmetic.distribute]
    exact e.symm

theorem bezout_live {p q : List Int} (h : Bezout p q) : Live p ∨ Live q := by
  cases a : lastDegree p with
  | some i => exact .inl ⟨i,((last_exact p _).mp a).2⟩
  | none =>
    cases b : lastDegree q with
    | some j => exact .inr ⟨j,((last_exact q _).mp b).2⟩
    | none =>
      have za := last_spec p
      have zb := last_spec q
      rw [a] at za
      rw [b] at zb
      have ea : eval 0 p = eval 0 [] := eval_identical _ _ za 0
      have eb : eval 0 q = eval 0 [] := eval_identical _ _ zb 0
      have e := eval_identical _ _ h.exact 0
      rw [plus_eval,product_eval,product_eval,ea,eb] at e
      change 0*eval 0 h.u+0*eval 0 h.v=h.stock+0*0 at e
      rw [PairArithmetic.zeroTimes,PairArithmetic.zeroTimes,Int.add_zero,Int.mul_zero,Int.add_zero] at e
      exact False.elim (h.live e.symm)

theorem complete {p q : List Int} (h : Bezout p q) :
    lastDegree (combine p q).row = some 0 := by
  let g := (combine p q).row
  have live := combine_live p q (bezout_live h)
  have cert := ActualStockGcd.common_receipts p q
  let B := DerivativeQuotient.inheritBezoutClean cert.1 cert.2 h
  let t := toStockConstant B
  cases e : lastDegree g with
  | none =>
    obtain ⟨k,nz⟩ := live
    have f := last_spec g
    rw [e] at f
    exact False.elim (nz (f k))
  | some d =>
    have dg := (last_exact g d).mp e
    have cap : IntegerDegree.Bound (coefficients [B.stock]) 0 := by
      intro k hk
      cases k with
      | zero => exact False.elim (Nat.lt_irrefl _ hk)
      | succ k => rfl
    have bound := stock_degree_budget t dg cap (k:=0) B.live
    exact congrArg some (Nat.le_zero.mp bound)

theorem exact_guard (p q : List Int) :
    lastDegree (combine p q).row = some 0 ↔ Nonempty (Bezout p q) :=
  ⟨fun h => ⟨constant_bezout p q ((last_exact _ _).mp h)⟩,fun ⟨h⟩ => complete h⟩

theorem nonconstant_shared {p q g : List Int} {d : Nat}
    (deg : IntegerDegree.Degree (coefficients g) (d+1))
    (gp : Divides g p) (gq : Divides g q) :
    lastDegree (combine p q).row ≠ some 0 := by
  intro H
  have G := (last_exact _ _).mp H
  exact Nat.not_succ_le_zero d
    (stock_degree_budget (ActualStockGcd.greatest_receipt gp gq) deg G.1 G.2)

#print axioms nonconstant_shared
/-- Any other greatest stock divisor has exactly the computed degree. -/
theorem canonical_degree {p q g : List Int} {i j : Nat}
    (dg : IntegerDegree.Degree (coefficients g) i)
    (dc : IntegerDegree.Degree (coefficients (combine p q).row) j)
    (gp : Divides g p) (gq : Divides g q)
    (great : ∀ {d : List Int}, Divides d p → Divides d q → Divides d g) : i=j := by
  have le := stock_degree_budget (ActualStockGcd.greatest_receipt gp gq) dg dc.1 dc.2
  let z := ActualStockGcd.common_receipts p q
  have ge := stock_degree_budget (great z.1 z.2) dc dg.1 dg.2
  exact Nat.le_antisymm le ge

#print axioms canonical_degree
#print axioms bezout_live
#print axioms complete
#print axioms exact_guard
end CoefficientPole.MasonCoprimeGuardClean
