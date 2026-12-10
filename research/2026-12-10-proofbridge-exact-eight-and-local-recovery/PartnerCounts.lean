import Std
namespace PartnerCounts

theorem sum_ge_double (L : List Nat) (h : ∀ n ∈ L, 2≤n) :
    2*L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons n tail ih =>
    have hn := h n (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons,List.sum_cons]
    omega

/-- A center with fewer than two partners per view on average has a singleton view. -/
theorem singleton_view (L : List Nat) (positive : ∀ n ∈ L, 1≤n)
    (cap : L.sum < 2*L.length) : ∃ n ∈ L, n=1 := by
  by_cases h : ∃ n ∈ L, n=1
  · exact h
  · exfalso
    have hh : ∀ x ∈ L, 2≤x := by
      intro x hx
      have hp := positive x hx
      have hn : x≠1 := fun he => h ⟨x,hx,he⟩
      omega
    have hc := sum_ge_double L hh
    omega

#print axioms singleton_view
end PartnerCounts
