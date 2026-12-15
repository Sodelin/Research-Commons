import MasonFiniteLattice1710
set_option autoImplicit false
namespace CoefficientPole.MasonFiniteLatticeMeasures
open MasonFiniteLattice (Row gcd lcm)
open StockPolynomialContent (content)
open IntegerPseudoEuclid (Live)
open ListDegree (coefficients)

theorem gcd_content (xs : List Row) :
    content (gcd xs).row=xs.foldr (fun a k=>Nat.gcd (content a) k) 0 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change content (MasonIntegralGcdTotal.compute p (gcd ps).row).row=_
    rw [MasonTotalGcdMeasures.content_exact,ih]
    rfl

theorem lcm_content (xs : List Row) :
    content (lcm xs).row=xs.foldr (fun a k=>Nat.lcm (content a) k) 1 := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change content (MasonIntegralLcmTotal.compute p (lcm ps).row).row=_
    rw [MasonTotalLcmMeasures.content_exact,ih]
    rfl

theorem lcm_live (xs : List Row) :
    Live (lcm xs).row ↔ ∀ p,p∈xs → Live p := by
  induction xs with
  | nil =>
    constructor
    · intro _ _ H
      cases H
    · intro _
      exact ⟨0,by decide⟩
  | cons p ps ih =>
    constructor
    · intro H a A
      have T := (MasonTotalLcmMeasures.live_iff p (lcm ps).row).mp H
      cases A with
      | head => exact T.1
      | tail _ E => exact ih.mp T.2 _ E
    · intro P
      exact (MasonTotalLcmMeasures.live_iff p (lcm ps).row).mpr
        ⟨P p (.head _),ih.mpr (fun a A=>P a (.tail _ A))⟩

theorem gcd_empty : (gcd []).row=[] := rfl

theorem lcm_empty : (lcm []).row=[1] := rfl

theorem fixture :
    (gcd [[2,2],[3,3],[0,0]]).row=[1,1] ∧
    (lcm [[2,2],[3,3],[1]]).row=[6,6] ∧
    (lcm [[2,2],[3,3],[0,0]]).row=[] := ⟨rfl,rfl,rfl⟩

theorem live_member_cases (xs : List Row) :
    (∃ p,p∈xs ∧ Live p) ∨ (∀ p,p∈xs → ∀ k,coefficients p k=0) := by
  induction xs with
  | nil =>
    exact .inr (fun _ H=>by cases H)
  | cons p ps ih =>
    cases h : ListDegree.lastDegree p with
    | some k => exact .inl ⟨p,.head _,⟨k,((ListDegree.last_exact _ _).mp h).2⟩⟩
    | none =>
      have e := ListDegree.last_spec p
      rw [h] at e
      cases ih with
      | inl W =>
        obtain ⟨q,S,T⟩ := W
        exact .inl ⟨q,.tail _ S,T⟩
      | inr W =>
        apply Or.inr
        intro q S
        cases S with
        | head => exact e
        | tail _ H => exact W q H

theorem gcd_live (xs : List Row) :
    Live (gcd xs).row ↔ ∃ p,p∈xs ∧ Live p := by
  constructor
  · intro H
    cases live_member_cases xs with
    | inl E => exact E
    | inr E =>
      obtain ⟨D⟩ := (MasonFiniteLattice.gcd_exact xs []).mpr
        (fun p h=>⟨MasonIntegralGcdTotal.zeroReceipt [] (E p h)⟩)
      obtain ⟨k,nz⟩ := H
      exact False.elim (nz (MasonIntegralLcmTotal.zeroMultiple (fun _=>rfl) D k))
  · intro ⟨p,A,B⟩
    obtain ⟨D⟩ := (MasonFiniteLattice.gcd_exact xs _).mp ⟨MasonIntegralGcdTotal.alias (fun _=>rfl)⟩ p A
    let G := StockQuotientDegree.recover (StockPolynomialPacking.lift D) B
    exact ⟨_,G.divisorExact.2⟩

#print axioms live_member_cases
#print axioms gcd_live
#print axioms gcd_content
#print axioms lcm_content
#print axioms lcm_live
#print axioms gcd_empty
#print axioms lcm_empty
#print axioms fixture
end CoefficientPole.MasonFiniteLatticeMeasures
