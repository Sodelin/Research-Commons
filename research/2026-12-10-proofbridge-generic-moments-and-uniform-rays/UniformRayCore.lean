import Std
namespace ProofBridge1315

/-- The only eventual truth of m*s ≤ c depends on the sign of s.
The same B bounds the crossover for arbitrary integral s. -/
theorem atomic_threshold (s c B m : Int) (hm : m > B)
    (h₁ : -B ≤ c) (h₂ : c ≤ B) :
    m*s ≤ c ↔ s < 0 ∨ (s = 0 ∧ 0 ≤ c) := by
  by_cases hs0 : s = 0
  · subst s
    simp
  · by_cases hsp : 0 < s
    · have h : m ≤ m*s := by
        simpa using Int.mul_le_mul_of_nonneg_left (show 1 ≤ s by omega)
          (show 0 ≤ m by omega)
      omega
    · have h : m*s ≤ -m := by
        simpa using Int.mul_le_mul_of_nonneg_left (show s ≤ -1 by omega)
          (show 0 ≤ m by omega)
      omega

theorem atomic_congruence (s c d m P : Int) (h : d ∣ P) :
    (d ∣ c - (m+P)*s) ↔ d ∣ c - m*s := by
  have hp : d ∣ P*s := by
    obtain ⟨k, hk⟩ := h
    exact ⟨k*s, by rw [hk, Int.mul_assoc]⟩
  have he : c - (m+P)*s = (c-m*s)-P*s := by rw [Int.add_mul]; omega
  rw [he]
  constructor
  · intro hq
    have hsum := Int.dvd_add hq hp
    have he' : (c-m*s)-P*s+P*s = c-m*s := by omega
    simpa only [he'] using hsum
  · intro hq
    exact Int.dvd_sub hq hp

/-- A quantifier-free one-parameter input, after fixing direction and error.
A Presburger elimination theorem is not assumed or reproved here. -/
inductive Test where
  | threshold (s c : Int)
  | residue (s c d : Int)
  | negate (a : Test)
  | both (a b : Test)
  | either (a b : Test)

def Test.holds (m : Int) : Test → Prop
  | .threshold s c => m*s ≤ c
  | .residue s c d => d ∣ c-m*s
  | .negate a => ¬ a.holds m
  | .both a b => a.holds m ∧ b.holds m
  | .either a b => a.holds m ∨ b.holds m

def Test.admits (B P : Int) : Test → Prop
  | .threshold _ c => -B ≤ c ∧ c ≤ B
  | .residue _ _ d => d ∣ P
  | .negate a => a.admits B P
  | .both a b => a.admits B P ∧ b.admits B P
  | .either a b => a.admits B P ∧ b.admits B P

theorem test_period (f : Test) {B P m : Int} (hP : 0 ≤ P)
    (hm : m > B) (hf : f.admits B P) :
    f.holds (m+P) ↔ f.holds m := by
  induction f with
  | threshold s c =>
      change -B ≤ c ∧ c ≤ B at hf
      change (m+P)*s ≤ c ↔ m*s ≤ c
      rw [atomic_threshold s c B (m+P) (by omega) hf.1 hf.2,
          atomic_threshold s c B m hm hf.1 hf.2]
  | residue s c d =>
      exact atomic_congruence s c d m P hf
  | negate a ih =>
      change ¬a.holds (m+P) ↔ ¬a.holds m
      rw [ih hf]
  | both a b ia ib =>
      change a.admits B P ∧ b.admits B P at hf
      change (a.holds (m+P) ∧ b.holds (m+P)) ↔ (a.holds m ∧ b.holds m)
      rw [ia hf.1, ib hf.2]
  | either a b ia ib =>
      change a.admits B P ∧ b.admits B P at hf
      change (a.holds (m+P) ∨ b.holds (m+P)) ↔ (a.holds m ∨ b.holds m)
      rw [ia hf.1, ib hf.2]

/-- Exact bounded-error candidate selector. No existence/attainment is
hidden: it is a separate hypothesis at both indices. -/
theorem unique_error_preserved (test : Int → Int → Prop)
    (m P e₀ e₁ : Int)
    (hperiod : ∀ e, test m e ↔ test (m+P) e)
    (h₀ : test m e₀)
    (hu : ∀ e, test (m+P) e → e = e₁) : e₀ = e₁ := by
  exact hu e₀ ((hperiod e₀).mp h₀)

theorem drift_after_unchanged_error (D T m P n₀ n₁ : Int)
    (h : D*n₀ - m*T = D*n₁ - (m+P)*T) :
    D*(n₁-n₀) = P*T := by
  rw [Int.add_mul] at h
  rw [Int.mul_sub]
  omega


theorem normalize_numerator (D m A b n T e : Int)
    (he : D*n = m*T+e) :
    D*(m*A+b*n) = m*(D*A+b*T)+b*e := by
  calc
    D*(m*A+b*n) = m*(D*A)+b*(D*n) := by
      simp only [Int.mul_add]
      ac_rfl
    _ = m*(D*A+b*T)+b*e := by
      rw [he]
      simp only [Int.mul_add]
      ac_rfl

theorem scale_threshold (D m A b n T e c : Int) (hD : 0 < D)
    (he : D*n = m*T+e) :
    m*A+b*n ≤ c ↔ m*(D*A+b*T) ≤ D*c-b*e := by
  have hnum := normalize_numerator D m A b n T e he
  constructor
  · intro h
    have hs := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ D by omega)
    rw [hnum] at hs
    omega
  · intro h
    have hs : D*(m*A+b*n) ≤ D*c := by rw [hnum]; omega
    exact Int.le_of_mul_le_mul_left hs hD

theorem scale_residue (D m A b n T e c d : Int) (hD : D ≠ 0)
    (he : D*n = m*T+e) :
    (d ∣ c-(m*A+b*n)) ↔ D*d ∣ D*c-b*e-m*(D*A+b*T) := by
  have hnum := normalize_numerator D m A b n T e he
  have hdiff : D*(c-(m*A+b*n)) = D*c-b*e-m*(D*A+b*T) := by
    rw [Int.mul_sub, hnum]
    omega
  rw [←hdiff, Int.mul_dvd_mul_iff_left hD]

theorem attainment_period (test : Int → Int → Prop) (m P C : Int)
    (hperiod : ∀ e, -C ≤ e → e ≤ C → (test m e ↔ test (m+P) e)) :
    (∃ e, -C ≤ e ∧ e ≤ C ∧ test m e) ↔
      ∃ e, -C ≤ e ∧ e ≤ C ∧ test (m+P) e := by
  constructor
  · rintro ⟨e, hl, hr, hx⟩
    exact ⟨e, hl, hr, (hperiod e hl hr).mp hx⟩
  · rintro ⟨e, hl, hr, hx⟩
    exact ⟨e, hl, hr, (hperiod e hl hr).mpr hx⟩

end ProofBridge1315
#print axioms ProofBridge1315.atomic_threshold
#print axioms ProofBridge1315.atomic_congruence
#print axioms ProofBridge1315.test_period
#print axioms ProofBridge1315.unique_error_preserved
#print axioms ProofBridge1315.drift_after_unchanged_error

#print axioms ProofBridge1315.scale_threshold
#print axioms ProofBridge1315.scale_residue
#print axioms ProofBridge1315.attainment_period

