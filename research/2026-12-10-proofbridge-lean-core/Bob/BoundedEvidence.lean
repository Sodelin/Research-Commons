import Lean

/-!
ProofBridge / Nolan Downard and Dot. Deterministic bounded-error evidence.
For a fixed menu and independent coordinatewise adversarial integer errors,
different target labels are distinguishable exactly when some coordinate's
predictions differ by more than the sum of their allowed errors. This is
interval arithmetic, not a novelty claim, distributional claim, or
assertion about tomography geometry or any actual case.
-/

namespace ProofBridge.BoundedEvidence

def Fits {I : Type} (pred budget data : I → Int) : Prop :=
  ∀ i, pred i - budget i ≤ data i ∧ data i ≤ pred i + budget i

theorem shared_reading_iff {I : Type} (a b p q : I → Int)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∃ data, Fits a p data ∧ Fits b q data) ↔
      ∀ i, a i - b i ≤ p i + q i ∧ b i - a i ≤ p i + q i := by
  constructor
  · rintro ⟨data, ha, hb⟩ i
    obtain ⟨ha₁, ha₂⟩ := ha i
    obtain ⟨hb₁, hb₂⟩ := hb i
    omega
  · intro h
    refine ⟨fun i => if a i - p i ≤ b i - q i then b i - q i else a i - p i, ?_, ?_⟩
    · intro i
      obtain ⟨hi₁, hi₂⟩ := h i
      have hpi := hp i
      by_cases hh : a i - p i ≤ b i - q i
      · simp only [if_pos hh]; omega
      · simp only [if_neg hh]; omega
    · intro i
      obtain ⟨hi₁, hi₂⟩ := h i
      have hqi := hq i
      by_cases hh : a i - p i ≤ b i - q i
      · simp only [if_pos hh]; omega
      · simp only [if_neg hh]; omega

theorem separated_iff {I : Type} (a b p q : I → Int)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (¬ ∃ data, Fits a p data ∧ Fits b q data) ↔
      ∃ i, p i + q i < a i - b i ∨ p i + q i < b i - a i := by
  classical
  rw [shared_reading_iff a b p q hp hq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro hnone
    apply h
    intro i
    constructor
    · exact Int.not_lt.mp (fun hlt => hnone ⟨i, Or.inl hlt⟩)
    · exact Int.not_lt.mp (fun hlt => hnone ⟨i, Or.inr hlt⟩)
  · rintro ⟨i, hi | hi⟩ hall
    · have h := (hall i).1
      omega
    · have h := (hall i).2
      omega

def Identifies {W I L : Type} (allowed : W → Prop) (label : W → L)
    (pred budget : W → I → Int) : Prop :=
  ∀ x y, allowed x → allowed y → ∀ data,
    Fits (pred x) (budget x) data → Fits (pred y) (budget y) data →
    label x = label y

theorem identifies_iff {W I L : Type} (allowed : W → Prop) (label : W → L)
    (pred budget : W → I → Int) (hn : ∀ w i, 0 ≤ budget w i) :
    Identifies allowed label pred budget ↔
      ∀ x y, allowed x → allowed y → label x ≠ label y →
        ∃ i, budget x i + budget y i < pred x i - pred y i ∨
          budget x i + budget y i < pred y i - pred x i := by
  classical
  constructor
  · intro hid x y hx hy hlabel
    apply (separated_iff _ _ _ _ (hn x) (hn y)).mp
    rintro ⟨data, hfx, hfy⟩
    exact hlabel (hid x y hx hy data hfx hfy)
  · intro h x y hx hy data hfx hfy
    apply Classical.byContradiction
    intro hlabel
    exact ((separated_iff _ _ _ _ (hn x) (hn y)).mpr (h x y hx hy hlabel))
      ⟨data, hfx, hfy⟩

#print axioms shared_reading_iff
#print axioms separated_iff
#print axioms identifies_iff

end ProofBridge.BoundedEvidence
