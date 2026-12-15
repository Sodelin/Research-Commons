import MasonIndependentCanonicalClient1530
set_option autoImplicit false
namespace CoefficientPole.MasonCompactDomain
open MasonCompactReport (compute Output)
open ListDegree (coefficients lastDegree last_exact last_spec)
open IntegerPseudoEuclid (Live)
open StockDerivativeStrip (run)
open MasonRawMultiplicityBasis (Basis)
open StockSparseBasis (taggedProduct)
open IntegerRowArithmetic (scale scale_coeff)
open PairArithmetic

private theorem notRejected {p : List Int} {n : Nat} (h : lastDegree p=some n) :
    compute p≠none := by
  unfold compute
  split
  · rename_i A
    unfold MasonNormalizedBasis.compute MasonRawMultiplicityBasis.compute run at A
    split at A
    · rename_i z
      cases h.symm.trans z
    · cases A
  · intro e
    cases e

theorem rejected_iff_scan (p : List Int) : compute p=none ↔ lastDegree p=none := by
  cases e : lastDegree p with
  | none =>
    constructor
    · intro _; rfl
    · intro _
      unfold compute
      split
      · rfl
      · rename_i B h
        unfold MasonNormalizedBasis.compute MasonRawMultiplicityBasis.compute run at h
        split at h
        · cases h
        · rename_i d z
          cases e.symm.trans z
  | some n =>
    exact ⟨fun w=>False.elim (notRejected e w),fun h=>by cases h⟩

theorem rejected_iff_zero (p : List Int) :
    compute p=none ↔ ∀ k,coefficients p k=0 := by
  constructor
  · intro h
    have z := last_spec p
    rw [(rejected_iff_scan p).mp h] at z
    exact z
  · intro h
    apply (rejected_iff_scan p).mpr
    cases e : lastDegree p with
    | none => rfl
    | some d => exact False.elim (((last_exact p d).mp e).2 (h d))

/-- Bare live input, without any externally supplied factor certificate,
    yields a concrete checked report witness. -/
def verified {p : List Int} (h : Live p) : {o : Output p // compute p=some o} :=
  match E : compute p with
  | some o => ⟨o,rfl⟩
  | none => False.elim (by
      obtain ⟨k,nz⟩ := h
      exact nz ((rejected_iff_zero p).mp E k))

theorem source_live {p : List Int} {O : Output p} (h : compute p=some O) : Live p := by
  cases E : lastDegree p with
  | none => exact False.elim (Option.noConfusion (((rejected_iff_scan p).mpr E).symm.trans h))
  | some d => exact ⟨d,((last_exact p d).mp E).2⟩

theorem accepted_iff_live (p : List Int) : (∃ o,compute p=some o) ↔ Live p :=
  ⟨fun ⟨_,e⟩=>source_live e, fun E=>⟨(verified E).1,(verified E).2⟩⟩

/-- Zero is rejected; an accepted empty list is exactly a live constant,
    not a missing or unverified factorization. -/
theorem empty_iff_constant {p : List Int} {O : Output p} (h : compute p=some O) :
    O.entries=[] ↔ lastDegree p=some 0 := by
  constructor
  · intro z
    cases d : lastDegree p with
    | none => exact False.elim (Option.noConfusion (((rejected_iff_scan p).mpr d).symm.trans h))
    | some i =>
      cases i with
      | zero => rfl
      | succ n =>
        have e := O.identity (n+1)
        rw [z] at e
        change coefficients p (n+1)=coefficients (scale (MasonSignedContentReadout.signed p) [1]) (n+1) at e
        rw [scale_coeff] at e
        change coefficients p (n+1)=MasonSignedContentReadout.signed p*0 at e
        exact False.elim (((last_exact p (n+1)).mp d).2 (e.trans (Int.mul_zero _)))
  · intro d
    have D := (last_exact p 0).mp d
    let B : Basis p := by
      refine ⟨[],?_,.nil,1,coefficients p 0,by decide,D.2,?_⟩
      · intro r e
        cases e
      · intro k
        rw [scale_coeff,scale_coeff,Int.one_mul]
        cases k with
        | zero =>
          change coefficients p 0=coefficients p 0*1
          exact ((timesComm _ 1).trans (Int.one_mul _)).symm
        | succ n =>
          change coefficients p (n+1)=coefficients p 0*0
          exact (D.1 _ (Nat.zero_lt_succ _)).trans (Int.mul_zero _).symm
    obtain ⟨A,e,obs⟩ := MasonIndependentCanonicalClient.actual_unique B .nil
    have E := Option.some.inj (h.symm.trans e)
    exact E.symm ▸ obs

#print axioms rejected_iff_scan
#print axioms rejected_iff_zero
#print axioms verified
#print axioms accepted_iff_live
#print axioms empty_iff_constant
end CoefficientPole.MasonCompactDomain
