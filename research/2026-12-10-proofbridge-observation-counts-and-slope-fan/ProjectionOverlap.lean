import Std

namespace ProjectionOverlap

def mass (bins : List (Nat × Nat)) : Nat :=
  (bins.map (fun (a,b) => a+b)).sum

def discrepancy (bins : List (Nat × Nat)) : Nat :=
  (bins.map (fun (a,b) => (a-b)+(b-a))).sum

def overlap (bins : List (Nat × Nat)) : Nat :=
  (bins.map (fun (a,b) => min a b)).sum

theorem split_identity (bins : List (Nat × Nat)) :
    discrepancy bins + 2 * overlap bins = mass bins := by
  induction bins with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    change ((a-b)+(b-a)+discrepancy rest) + 2*(min a b+overlap rest) =
      a+b+mass rest
    by_cases h : a ≤ b
    · rw [Nat.min_eq_left h]
      omega
    · rw [Nat.min_eq_right (by omega : b ≤ a)]
      omega

theorem overlap_zero (bins : List (Nat × Nat)) :
    overlap bins = 0 ↔ ∀ p ∈ bins, p.1 = 0 ∨ p.2 = 0 := by
  induction bins with
  | nil => simp [overlap]
  | cons p rest ih =>
    rcases p with ⟨a,b⟩
    have hm : min a b = 0 ↔ a=0 ∨ b=0 := by
      by_cases h : a ≤ b
      · rw [Nat.min_eq_left h]; omega
      · rw [Nat.min_eq_right (by omega : b ≤ a)]; omega
    change min a b + overlap rest = 0 ↔ _
    have ha : min a b + overlap rest = 0 ↔ min a b = 0 ∧ overlap rest = 0 := by omega
    rw [ha, ih, hm]
    constructor
    · rintro ⟨hp, hrest⟩ q hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst q
        exact hp
      · exact hrest q hq
    · intro h
      exact ⟨h (a,b) (by simp), fun q hq => h q (by simp [hq])⟩

/-- A projection attains the mass upper bound exactly when its two signs never overlap. -/
theorem full_discrepancy_iff (bins : List (Nat × Nat)) :
    discrepancy bins = mass bins ↔ ∀ p ∈ bins, p.1 = 0 ∨ p.2 = 0 := by
  rw [← overlap_zero]
  have h := split_identity bins
  omega

#print axioms full_discrepancy_iff
end ProjectionOverlap
