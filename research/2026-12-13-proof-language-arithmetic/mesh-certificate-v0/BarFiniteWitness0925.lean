import GaugeBar
set_option autoImplicit false
namespace BarFiniteWitness0925
open ModulusZone (Value)
open RelationalTail (mid)
open GaugeBar (Branch Bar)

inductive Witness (Q : Value → Value → Prop) : Value → Value → Prop
  | leaf {a b} : Q a b → Witness Q a b
  | split {a b} : Witness Q a (mid a b) → Witness Q (mid a b) b → Witness Q a b

def Hits (Q : Value → Value → Prop) (a b : Value) :=
    ∀ l r, Branch a b l r → ∃ n, Q (l n) (r n)

theorem from_bar {a b : Value} (bar : Bar a b) {Q : Value → Value → Prop}
    (hits : Hits Q a b) : Witness Q a b := by
  apply bar _ (fun _ _ => Witness.split)
  intro l r branch
  obtain ⟨n,h⟩ := hits l r branch
  exact ⟨n,.leaf h⟩

theorem fold {a b : Value} {Q : Value → Value → Prop}
    (h : Witness Q a b) (join : ∀ x y, Q x (mid x y) → Q (mid x y) y → Q x y) : Q a b := by
  induction h with
  | leaf h => exact h
  | split p q ihP ihQ => exact join _ _ ihP ihQ

theorem bar_iff (a b : Value) :
    Bar a b ↔ ∀ Q, Hits Q a b → Witness Q a b := by
  exact ⟨fun h _ hits => from_bar h hits,fun h Q join hits => fold (h Q hits) join⟩

/-- A finite witness itself meets every branch; a branch is not part of
    the certificate. No monotonicity of Q is used in either direction. -/
theorem hits {a b : Value} {Q : Value → Value → Prop} (w : Witness Q a b) :
    Hits Q a b := by
  induction w with
  | leaf h =>
    intro l r p
    exact ⟨0,p.1.symm ▸ p.2.1.symm ▸ h⟩
  | @split x y h k ihH ihK =>
    intro l r p
    have c := p.2.2 0
    unfold GaugeBar.Child at c
    rw [p.1,p.2.1] at c
    let l' := fun n => l (n+1)
    let r' := fun n => r (n+1)
    cases c with
    | inl c =>
      obtain ⟨n,e⟩ := ihH l' r' ⟨c.1,c.2,fun n => p.2.2 (n+1)⟩
      exact ⟨n+1,e⟩
    | inr c =>
      obtain ⟨n,e⟩ := ihK l' r' ⟨c.1,c.2,fun n => p.2.2 (n+1)⟩
      exact ⟨n+1,e⟩

theorem exactly (a b : Value) (bar : Bar a b) (Q : Value → Value → Prop) :
    Witness Q a b ↔ Hits Q a b := ⟨hits,from_bar bar⟩

private def nextBad {Q : Value → Value → Prop}
    (d : ∀ x y, Decidable (Q x y))
    (join : ∀ x y, Q x (mid x y) → Q (mid x y) y → Q x y)
    (p : { xy : Value × Value // ¬ Q xy.1 xy.2 }) :
    { xy : Value × Value // ¬ Q xy.1 xy.2 } :=
  match d p.val.1 (mid p.val.1 p.val.2) with
  | .isTrue h => ⟨(mid p.val.1 p.val.2,p.val.2),fun k=>p.property (join _ _ h k)⟩
  | .isFalse h => ⟨(p.val.1,mid p.val.1 p.val.2),h⟩

private theorem childBad {Q : Value → Value → Prop}
    (d : ∀ x y, Decidable (Q x y))
    (join : ∀ x y, Q x (mid x y) → Q (mid x y) y → Q x y)
    (p : { xy : Value × Value // ¬ Q xy.1 xy.2 }) :
    GaugeBar.Child p.val.1 p.val.2 (nextBad d join p).val.1 (nextBad d join p).val.2 := by
  unfold nextBad
  cases d p.val.1 (mid p.val.1 p.val.2) with
  | isTrue _ => exact Or.inr ⟨rfl,rfl⟩
  | isFalse _ => exact Or.inl ⟨rfl,rfl⟩

/-- A decision procedure for a specific join-closed predicate makes the
    branch-to-root implication constructive. Contrast unrestricted Bar,
    which quantifies over arbitrary, possibly nondecidable predicates. -/
theorem decidable_closed {a b : Value} {Q : Value → Value → Prop}
    (d : ∀ x y, Decidable (Q x y))
    (join : ∀ x y, Q x (mid x y) → Q (mid x y) y → Q x y)
    (h : Hits Q a b) : Q a b := by
  cases d a b with
  | isTrue p => exact p
  | isFalse p =>
    let g : Nat → { xy : Value × Value // ¬ Q xy.1 xy.2 } :=
      Nat.rec ⟨(a,b),p⟩ (fun _ x => nextBad d join x)
    let l := fun n => (g n).val.1
    let r := fun n => (g n).val.2
    have bch : Branch a b l r := ⟨rfl,rfl,fun n=>childBad d join (g n)⟩
    obtain ⟨n,w⟩ := h l r bch
    exact False.elim ((g n).property w)

/-- When finite certificate existence can itself be decided, no ambient Bar
    is needed. This theorem does not assume that Q-decidability decides it. -/
theorem decidable_witness {a b : Value} {Q : Value → Value → Prop}
    (d : ∀ x y, Decidable (Witness Q x y)) (h : Hits Q a b) :
    Witness Q a b := by
  apply decidable_closed d (fun _ _ => Witness.split)
  intro l r branch
  obtain ⟨n,w⟩ := h l r branch
  exact ⟨n,.leaf w⟩

#print axioms decidable_closed
#print axioms decidable_witness
#print axioms from_bar
#print axioms fold
#print axioms bar_iff
#print axioms hits
#print axioms exactly
end BarFiniteWitness0925
