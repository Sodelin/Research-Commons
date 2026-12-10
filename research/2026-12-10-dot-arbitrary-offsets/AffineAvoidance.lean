import Lean

namespace ProofBridge.AffineAvoidance

def freshAfter (lo : Nat) : List Nat → Nat
  | [] => lo + 1
  | b :: bs => max b (freshAfter lo bs) + 1

theorem freshAfter_bounds (lo : Nat) (bad : List Nat) :
    lo < freshAfter lo bad ∧ ∀ b ∈ bad, b < freshAfter lo bad := by
  induction bad with
  | nil =>
    constructor
    · simp [freshAfter]
    · simp
  | cons a bs ih =>
    have h₁ : a ≤ max a (freshAfter lo bs) := Nat.le_max_left _ _
    have h₂ : freshAfter lo bs ≤ max a (freshAfter lo bs) := Nat.le_max_right _ _
    constructor
    · have hlo := ih.1
      simp only [freshAfter]
      omega
    · intro b hb
      simp only [List.mem_cons] at hb
      simp only [freshAfter]
      cases hb with
      | inl he => subst b; omega
      | inr ht => have h := ih.2 b ht; omega

theorem avoidSingleHits (bad : List (Nat → Prop))
    (unique : ∀ p ∈ bad, ∀ x y, p x → p y → x = y)
    (lo : Nat) : ∃ n, lo < n ∧ ∀ p ∈ bad, ¬ p n := by
  classical
  have cover (L : List (Nat → Prop))
      (hL : ∀ p ∈ L, ∀ x y, p x → p y → x = y) :
      ∃ bs : List Nat, ∀ p ∈ L, ∀ x, p x → x ∈ bs := by
    induction L with
    | nil => exact ⟨[], by simp⟩
    | cons p L ih =>
      have htail : ∀ q ∈ L, ∀ x y, q x → q y → x = y := by
        intro q hq x y hx hy
        exact hL q (by simp [hq]) x y hx hy
      obtain ⟨bs, hbs⟩ := ih htail
      by_cases h : ∃ x : Nat, p x
      · obtain ⟨x, hx⟩ := h
        refine ⟨x :: bs, ?_⟩
        intro q hq y hy
        simp only [List.mem_cons] at hq ⊢
        rcases hq with rfl | hq
        · exact Or.inl (hL q (by simp) y x hy hx)
        · exact Or.inr (hbs q hq y hy)
      · refine ⟨bs, ?_⟩
        intro q hq x hx
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · exact False.elim (h ⟨x, hx⟩)
        · exact hbs q hq x hx
  obtain ⟨bs, hbs⟩ := cover bad unique
  have h := freshAfter_bounds lo bs
  refine ⟨freshAfter lo bs, h.1, ?_⟩
  intro p hp hpval
  exact (Nat.lt_irrefl _) (h.2 _ (hbs p hp _ hpval))

theorem affineZero_unique (a b : Int) (ha : a ≠ 0) {x y : Nat}
    (hx : a * (x : Int) + b = 0) (hy : a * (y : Int) + b = 0) : x = y := by
  have hm : a * (x : Int) = a * (y : Int) := by omega
  have hxy : (x : Int) = (y : Int) := Int.eq_of_mul_eq_mul_left ha hm
  omega

end ProofBridge.AffineAvoidance
