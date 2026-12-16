namespace FiniteFiberEvidence0635

universe u v
variable {X : Type u} {Q : Type v}
def Same (ask : X → Q → Bool) (x y : X) : Prop := ∀ i, ask x i = ask y i
def Agree (ask : X → Q → Bool) (qs : List Q) (x y : X) : Prop :=
  ∀ i, i ∈ qs → ask x i = ask y i
def Saturated (ask : X → Q → Bool) (U : X → Prop) : Prop :=
  ∀ x y, Same ask x y → U x → U y
def LocallyCertified (ask : X → Q → Bool) (U : X → Prop) : Prop :=
  ∀ x, U x → ∃ qs : List Q, ∀ y, Agree ask qs x y → U y

theorem localImpliesSaturated {ask : X → Q → Bool} {U : X → Prop}
    (h : LocallyCertified ask U) : Saturated ask U := by
  intro x y eq hx
  obtain ⟨qs,cert⟩ := h x hx
  exact cert y (fun i _ => eq i)

theorem exactLocalSaturationCriterion (ask : X → Q → Bool) :
    (∀ U : X → Prop, Saturated ask U → LocallyCertified ask U) ↔
      (∀ x, ∃ qs : List Q, ∀ y, Agree ask qs x y → Same ask x y) := by
  constructor
  · intro h x
    have C : Saturated ask (Same ask x) := fun _ _ e f i => (f i).trans (e i)
    exact h (Same ask x) C x (fun _ => rfl)
  · intro h U S x xx
    obtain ⟨qs,iso⟩ := h x
    exact ⟨qs, fun y e => S x y (iso y e) xx⟩

private def upper : List Nat → Nat
  | [] => 0
  | n :: ns => max n (upper ns)

private theorem mem_le_upper {i : Nat} {qs : List Nat} (h : i ∈ qs) :
    i ≤ upper qs := by
  induction qs with
  | nil => cases h
  | cons a as ih =>
    cases List.mem_cons.mp h with
    | inl e => exact e ▸ Nat.le_max_left a (upper as)
    | inr h => exact Nat.le_trans (ih h) (Nat.le_max_right a (upper as))

def bits (s : Nat → Bool) (i : Nat) : Bool := s i
def allZero (s : Nat → Bool) : Prop := ∀ i, s i = false

theorem zeroIsSaturated : Saturated bits allZero := by
  intro x y h H i
  exact (h i).symm.trans (H i)

theorem zeroHasNoFiniteCertificate : ¬ LocallyCertified bits allZero := by
  intro Hloc
  obtain ⟨qs,cert⟩ := Hloc (fun _ => false) (fun _ => rfl)
  let k := (upper qs).succ
  let s := fun j : Nat => j == k
  have a : Agree bits qs (fun _ => false) s := by
    intro j hj
    change false = (j == k)
    have lt : j < k := Nat.lt_succ_of_le (mem_le_upper hj)
    simp [Nat.ne_of_lt lt]
  have no := cert s a k
  have yes : s k = true := by simp [s]
  rw [yes] at no
  cases no

#print axioms localImpliesSaturated
#print axioms exactLocalSaturationCriterion
#print axioms zeroIsSaturated
#print axioms zeroHasNoFiniteCertificate

end FiniteFiberEvidence0635
