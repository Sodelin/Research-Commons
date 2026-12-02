import ThueMorsePhaseAliasing
set_option warningAsError true
open ThueMorseBits ResearchCommons.ThueMorsePhaseAliasing

def queryWidth : List Nat → Nat
  | [] => 0
  | i :: xs => i + 1 + queryWidth xs

theorem queryWidth_bound (i : Nat) (xs : List Nat) (h : i ∈ xs) :
    i < queryWidth xs := by
  induction xs with
  | nil => simp at h
  | cons j xs ih =>
    simp only [List.mem_cons] at h
    change i < j + 1 + queryWidth xs
    rcases h with h | h
    · omega
    · have hb := ih h
      omega

theorem scattered_aliased_options (a gap : Nat) (queries : List Nat) :
    ∃ b, a + gap < b ∧
      (∀ i, i ∈ queries → t (i+a) = t (i+b)) ∧
      ∀ N, (∃ i, N ≤ i ∧ t (i+a) = t (i+b)) ∧
           (∃ i, N ≤ i ∧ t (i+a) ≠ t (i+b)) := by
  obtain ⟨b, hi, hpre, htail⟩ :=
    prefix_aliases_with_cofinal_separation a (queryWidth queries) gap
  exact ⟨b, hi, fun i h => hpre i (queryWidth_bound i queries h), htail⟩

theorem no_finite_queries_certify_eventual_agreement (a : Nat) :
    ¬∃ queries : List Nat, ∀ b,
      (∀ i, i ∈ queries → t (i+a) = t (i+b)) →
      ∃ N, ∀ i, N ≤ i → t (i+a) = t (i+b) := by
  rintro ⟨queries, h⟩
  obtain ⟨b, _, hquery, htail⟩ := scattered_aliased_options a 0 queries
  obtain ⟨N, hall⟩ := h b hquery
  obtain ⟨i, hN, hne⟩ := (htail N).2
  exact hne (hall i hN)

#print axioms scattered_aliased_options
#print axioms no_finite_queries_certify_eventual_agreement
