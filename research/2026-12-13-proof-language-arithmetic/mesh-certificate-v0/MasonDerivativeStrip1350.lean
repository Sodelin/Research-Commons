import MasonStockQuotientDegree
set_option autoImplicit false
namespace CoefficientPole.StockDerivativeStrip
open ListDegree (coefficients diffList lastDegree last_exact diff_last)
open IntegerDegree (Degree)
open IntegerPseudoEuclid (combine)
open StockQuotientDegree (derivativeDegrees)
open StockPolynomialPacking (Divides stock_degree_budget)
open DerivativeCommonFactors (Common)
open IntegerRowArithmetic (scale)

abbrev next (p : List Int) := (combine p (diffList p)).row

/-- The actual derivative divisor can be no larger than the live
    derivative. This rejects a nonconstant self-loop without factoring. -/
theorem step_drop {p : List Int} {n : Nat} (D : Degree (coefficients p) (n+1)) :
    let t := derivativeDegrees p ⟨n+1,D.2⟩
    t.divisor<n+1 := by
  intro t
  have dd := (last_exact _ _).mp ((diff_last p n).mpr ((last_exact _ _).mpr D))
  have b := stock_degree_budget (ActualStockGcd.derivativeCommon p).derived t.divisorExact dd.1 dd.2
  exact Nat.lt_succ_of_le b

theorem removal_positive {p : List Int} {n : Nat} (D : Degree (coefficients p) (n+1)) :
    0<(derivativeDegrees p ⟨n+1,D.2⟩).quotient := by
  let t := derivativeDegrees p ⟨n+1,D.2⟩
  by_cases z : t.quotient=0
  · have sd : n+1=t.source :=
      Option.some.inj (((last_exact _ _).mpr D).symm.trans ((last_exact _ _).mpr t.sourceExact))
    have sf := sd.trans t.split
    rw [z,Nat.add_zero] at sf
    have h : t.divisor<n+1 := step_drop D
    exact False.elim (Nat.ne_of_lt h sf.symm)
  · exact Nat.pos_of_ne_zero z

/-- Every edge contains the actual stock divisibility receipts for both
    the source and its derivative. The remaining degree decreases. -/
inductive Trace : List Int → Nat → List Int → Nat → Type where
  | stop {p : List Int} (D : Degree (coefficients p) 0) : Trace p 0 p 0
  | hop {p last : List Int} {n k h : Nat} (D : Degree (coefficients p) (n+1))
      (C : Common (next p) p) (drop : k<n+1) (T : Trace (next p) k last h) :
      Trace p (n+1) last (h+1)

structure Result (p : List Int) (n : Nat) where
  terminal : List Int
  count : Nat
  trace : Trace p n terminal count
  bound : count≤n

/-- Fuel decreases, but each stored hop is certified from the degree of the
    actual output, not from that fuel or a guessed bound. -/
def build (fuel : Nat) (p : List Int) (n : Nat) (D : Degree (coefficients p) n)
    (enough : n≤fuel) : Result p n := by
  induction fuel generalizing p n with
  | zero =>
    cases n with
    | zero => exact ⟨p,0,.stop D,Nat.le_refl _⟩
    | succ n => exact False.elim (Nat.not_succ_le_zero _ enough)
  | succ fuel ih =>
    cases n with
    | zero => exact ⟨p,0,.stop D,Nat.le_refl _⟩
    | succ n =>
      let t := derivativeDegrees p ⟨n+1,D.2⟩
      have drop := step_drop D
      have up : t.divisor≤fuel := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le drop enough)
      let tail := ih (next p) t.divisor t.divisorExact up
      exact ⟨tail.terminal,tail.count+1,.hop D (ActualStockGcd.derivativeCommon p) drop tail.trace,
        Nat.succ_le_succ (Nat.le_trans tail.bound (Nat.le_of_lt_succ drop))⟩

def run (p : List Int) : Option (Σ n,Result p n) :=
  match eq : lastDegree p with
  | none => none
  | some n => some ⟨n,build n p n ((last_exact _ _).mp eq) (Nat.le_refl _)⟩

theorem terminal_exact {p t : List Int} {n h : Nat} (T : Trace p n t h) :
    lastDegree t=some 0 := by
  induction T with
  | stop D => exact (last_exact _ _).mpr D
  | hop _ _ _ _ ih => exact ih

def snapshots {p t : List Int} {n h : Nat} : Trace p n t h → List Nat
  | .stop _ => [0]
  | .hop (n:=j) _ _ _ T => (j+1)::snapshots T

theorem fourth_power :
    ((run [1,-4,6,-4,1]).map (fun z=>snapshots z.2.trace))=some [4,3,2,1,0] := by
  rfl

#print axioms step_drop
#print axioms removal_positive
#print axioms build
#print axioms run
#print axioms terminal_exact
#print axioms fourth_power
end CoefficientPole.StockDerivativeStrip

