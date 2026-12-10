import Lean
namespace ProofBridge.Flow
structure Edge (V : Type) where
  src : V
  dst : V
  amount : Int

def edgeMass {V : Type} : List (Edge V) → Int
  | [] => 0
  | e :: es => e.amount + edgeMass es

def arrival {V : Type} (p : V → Int) : List (Edge V) → Int
  | [] => 0
  | e :: es => p e.dst * e.amount + arrival p es

def departure {V : Type} (p : V → Int) : List (Edge V) → Int
  | [] => 0
  | e :: es => p e.src * e.amount + departure p es

theorem mass_le_potential_flux {V : Type} (p : V → Int) (es : List (Edge V))
    (hn : ∀ e ∈ es, 0 ≤ e.amount)
    (ha : ∀ e ∈ es, p e.src + 1 ≤ p e.dst) :
    edgeMass es ≤ arrival p es - departure p es := by
  induction es with
  | nil => simp [edgeMass, arrival, departure]
  | cons e rest ih =>
    have hw := hn e (by simp)
    have hp := ha e (by simp)
    have hf : e.amount ≤ p e.dst*e.amount-p e.src*e.amount := by
      have h := Int.mul_le_mul_of_nonneg_right hp hw
      rw [Int.add_mul, Int.one_mul] at h
      omega
    have hr := ih (fun x hx => hn x (List.mem_cons_of_mem e hx))
      (fun x hx => ha x (List.mem_cons_of_mem e hx))
    simp only [edgeMass, arrival, departure]
    omega

theorem edgeAmount_le_mass {V : Type} {e : Edge V} {es : List (Edge V)}
    (hn : ∀ x ∈ es, 0 ≤ x.amount) (he : e ∈ es) : e.amount ≤ edgeMass es := by
  have nonneg : ∀ ls : List (Edge V), (∀ x ∈ ls, 0 ≤ x.amount) → 0 ≤ edgeMass ls := by
    intro ls
    induction ls with
    | nil => simp [edgeMass]
    | cons x rest ih =>
      intro hall
      have hx := hall x (by simp)
      have htail := ih (fun y hy => hall y (List.mem_cons_of_mem x hy))
      simp only [edgeMass]
      omega
  induction es with
  | nil => simp at he
  | cons x rest ih =>
    have hx := hn x (by simp)
    have hnr : ∀ y ∈ rest, 0 ≤ y.amount := fun y hy => hn y (List.mem_cons_of_mem x hy)
    rcases List.mem_cons.mp he with rfl | hr
    · have h := nonneg rest hnr
      simp only [edgeMass]
      omega
    · have h := ih hnr hr
      simp only [edgeMass]
      omega

theorem balanced_potential_has_zero_flow {V : Type} (p : V → Int) (es : List (Edge V))
    (hn : ∀ e ∈ es, 0 ≤ e.amount)
    (ha : ∀ e ∈ es, p e.src + 1 ≤ p e.dst)
    (hb : arrival p es = departure p es) : ∀ e ∈ es, e.amount = 0 := by
  intro e he
  have h₁ := mass_le_potential_flux p es hn ha
  have h₂ := edgeAmount_le_mass hn he
  have h₃ := hn e he
  omega
end ProofBridge.Flow
