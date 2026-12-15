import MasonDerivativeStrip1350
set_option autoImplicit false
namespace CoefficientPole.MasonStripDegreeBudget
open StockDerivativeStrip (Trace)
open ListDegree (coefficients last_exact)
open IntegerDegree (Degree)
open StockQuotientDegree (recover)
open StockPolynomialPacking (Divides)

def removedTotal : List Nat → Nat
  | [] => 0
  | n::ns => n + removedTotal ns

def current {p t : List Int} {d h : Nat} : Trace p d t h → Degree (coefficients p) d
  | .stop e => e
  | .hop e _ _ _ => e

theorem degree_unique {p : List Int} {n m : Nat}
    (h : Degree (coefficients p) n) (k : Degree (coefficients p) m) : n=m :=
  Option.some.inj (((last_exact _ _).mpr h).symm.trans ((last_exact _ _).mpr k))

structure Budget (n h : Nat) where
  amounts : List Nat
  length_exact : amounts.length = h
  total_exact : removedTotal amounts = n
  each_positive : ∀ k,k∈amounts → 0<k

def budget {p t : List Int} {d h : Nat} (T : Trace p d t h) : Budget d h :=
  match T with
  | .stop _ => ⟨[],rfl,rfl,by intro k e; cases e⟩
  | .hop (n:=n) (k:=k) (h:=h) D C drop tail => by
    let stock := recover C.original ⟨n+1,D.2⟩
    let prior := budget tail
    have eq := DerivativeQuotient.degree_split C.original D (current tail) stock.quotientExact
    have pos : 0<stock.quotient := by
      cases e : stock.quotient with
      | zero =>
        have e' := eq.trans (congrArg (k+·) e)
        rw [Nat.add_zero] at e'
        exact False.elim (Nat.ne_of_lt drop e'.symm)
      | succ z => exact Nat.zero_lt_succ _
    exact ⟨stock.quotient::prior.amounts,congrArg Nat.succ prior.length_exact,
      (congrArg (stock.quotient+·) prior.total_exact).trans
        ((Nat.add_comm stock.quotient k).trans eq.symm),
      fun q hq => by
        cases hq with
        | head => exact pos
        | tail _ e => exact prior.each_positive q e⟩
termination_by structural T

theorem exact_total {p t : List Int} {n h : Nat} (T : Trace p n t h) :
    removedTotal (budget T).amounts=n := (budget T).total_exact

theorem power_fixture_budget :
    ((StockDerivativeStrip.run [1,-4,6,-4,1]).map (fun z=>(budget z.2.trace).amounts)) =
      some [1,1,1,1] := by rfl

#print axioms current
#print axioms budget
#print axioms exact_total
#print axioms power_fixture_budget
end CoefficientPole.MasonStripDegreeBudget
