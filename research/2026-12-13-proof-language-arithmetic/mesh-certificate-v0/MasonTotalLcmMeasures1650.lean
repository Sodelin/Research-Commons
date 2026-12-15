import MasonIntegralLcmTotal1650
set_option autoImplicit false
namespace CoefficientPole.MasonTotalLcmMeasures
open MasonIntegralLcmTotal (compute Result zero_left zero_right zero_alias)
open ListDegree (coefficients lastDegree last_exact last_spec)
open StockPolynomialContent (content)
open IntegerPseudoEuclid (Live)

private theorem no_support {p : List Int} (H : lastDegree p=none) : ∀ k,coefficients p k=0 := by
  have h := last_spec p
  rw [H] at h
  exact h

private theorem no_content {p : List Int} (H : lastDegree p=none) : content p=0 :=
  MasonGaussClose.content_alias (q:=[]) (no_support H)

theorem content_exact (p q : List Int) : content (compute p q).row=Nat.lcm (content p) (content q) := by
  unfold compute
  split
  · rename_i H
    rw [no_content H,Nat.lcm_zero_left]
    rfl
  · rename_i i H
    split
    · rename_i E
      rw [no_content E,Nat.lcm_zero_right]
      rfl
    · rename_i j E
      exact (MasonIntegralLcm.compute ⟨i,((last_exact _ _).mp H).2⟩ ⟨j,((last_exact _ _).mp E).2⟩).content_exact

theorem live_iff (p q : List Int) : Live (compute p q).row ↔ Live p ∧ Live q := by
  unfold compute
  split
  · rename_i H
    exact ⟨fun ⟨_,hn⟩=>False.elim (hn rfl),fun ⟨⟨_,hn⟩,_⟩=>False.elim (hn (no_support H _))⟩
  · rename_i i H
    split
    · rename_i E
      exact ⟨fun ⟨_,hn⟩=>False.elim (hn rfl),fun ⟨_,⟨_,hn⟩⟩=>False.elim (hn (no_support E _))⟩
    · rename_i j E
      have P : Live p := ⟨i,((last_exact _ _).mp H).2⟩
      have Q : Live q := ⟨j,((last_exact _ _).mp E).2⟩
      exact ⟨fun _=>⟨P,Q⟩,fun _=>(MasonIntegralLcm.compute P Q).live⟩

theorem literal_zero_iff (p q : List Int) :
    (compute p q).row=[] ↔ (∀ i,coefficients p i=0) ∨ (∀ i,coefficients q i=0) := by
  constructor
  · intro Z
    cases P : lastDegree p with
    | none => exact .inl (no_support P)
    | some i =>
      cases Q : lastDegree q with
      | none => exact .inr (no_support Q)
      | some j =>
        have L := (live_iff p q).mpr ⟨⟨i,((last_exact _ _).mp P).2⟩,⟨j,((last_exact _ _).mp Q).2⟩⟩
        obtain ⟨_,h⟩ := L
        rw [Z] at h
        exact False.elim (h rfl)
  · exact zero_alias p q

#print axioms content_exact
#print axioms live_iff
#print axioms literal_zero_iff
end CoefficientPole.MasonTotalLcmMeasures
