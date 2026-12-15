import MasonInventoryReadout1340
set_option autoImplicit false
namespace CoefficientPole.MasonRosterDegrees
open StockPowerInventory (Roster)
open ListDegree (coefficients diffList diff_coeff lastDegree last_exact last_spec)
open IntegerDegree (Degree)
open StockPolynomialPacking (Bezout)
open IntegerPseudoEuclid (Live)
open IntegerRowArithmetic (product)
open PolynomialPowerWronskian (power)
open FiniteFactorDegrees (product_degree power_degree)

theorem base_live {f : List Int} (H : Bezout f (diffList f)) : Live f := by
  rcases MasonCoprimeGuardClean.bezout_live H with v | ⟨k,nz⟩
  · exact v
  · exact ⟨k+1,fun h=>nz (by rw [diff_coeff]; exact (IntegerDegree.derivative_coeff_zero _ _).mpr h)⟩

def degreeScan (f : List Int) (live : Live f) : {n : Nat // Degree (coefficients f) n} :=
  match e : lastDegree f with
  | some d => ⟨d,(last_exact _ _).mp e⟩
  | none => False.elim (by
      obtain ⟨k,nz⟩ := live
      have h := last_spec f
      rw [e] at h
      exact nz (h k))

structure Readings (p g r : List Int) where
  original : Nat
  common : Nat
  reduced : Nat
  original_exact : Degree (coefficients p) original
  common_exact : Degree (coefficients g) common
  reduced_exact : Degree (coefficients r) reduced

private theorem unit_deg : Degree (coefficients [1]) 0 := by
  refine ⟨?_,?_⟩
  · intro k h
    cases k with
    | zero => exact False.elim (Nat.lt_irrefl _ h)
    | succ k => rfl
  · intro h; cases h

def read {p g r h : List Int} (T : Roster p g r h) : Readings p g r :=
  match T with
  | .nil => ⟨0,0,0,unit_deg,unit_deg,unit_deg⟩
  | .cons f n F _ tail =>
    let d := degreeScan f (base_live F)
    let prior := read tail
    ⟨d.1*(n+1)+prior.original,d.1*n+prior.common,d.1+prior.reduced,
     product_degree (power_degree f d.1 (n+1) d.2) prior.original_exact,
     product_degree (power_degree f d.1 n d.2) prior.common_exact,
     product_degree d.2 prior.reduced_exact⟩
termination_by structural T

theorem computed_without_degrees {p g r h : List Int} (T : Roster p g r h) :
    lastDegree p = some (read T).original ∧
    lastDegree (IntegerPseudoEuclid.combine p (diffList p)).row = some (read T).common ∧
    lastDegree (ActualStockGcd.derivativeCommon p).original.q = some (read T).reduced :=
  let d := read T
  ⟨(last_exact _ _).mpr d.original_exact,MasonInventoryReadout.readout T d.common_exact d.reduced_exact⟩

private def stock {a b : List Int} (e : lastDegree (IntegerPseudoEuclid.combine a b).row=some 0) :
    Bezout a b := IntegerPseudoEuclid.constant_bezout a b ((last_exact _ _).mp e)

private def fixtureRows : Σ p g r h, Roster p g r h := by
  let tail := Roster.cons [1,1] 2 (stock (by rfl)) (stock (by rfl)) Roster.nil
  let middle := Roster.cons [-1,1] 3 (stock (by rfl)) (stock (by rfl)) tail
  exact ⟨_,_,_,_,Roster.cons [0,1] 4 (stock (by rfl)) (stock (by rfl)) middle⟩

theorem three_factor_fixture :
    let ⟨_,_,_,_,T⟩ := fixtureRows
    let d := read T
    (d.original,d.common,d.reduced) = (12,9,3) := by rfl

#print axioms three_factor_fixture
#print axioms base_live
#print axioms read
#print axioms computed_without_degrees
end CoefficientPole.MasonRosterDegrees
