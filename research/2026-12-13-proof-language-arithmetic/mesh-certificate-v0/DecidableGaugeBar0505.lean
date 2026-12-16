import GaugeBar
set_option autoImplicit false
namespace CoefficientPole.DecidableGaugeBar0505
open ModulusZone (Value)
open RelationalTail (mid)

private def child (Q : Value → Value → Prop) [∀ x y, Decidable (Q x y)] (p : Value × Value) : Value × Value :=
  if Q p.1 (mid p.1 p.2) then (mid p.1 p.2,p.2) else (p.1,mid p.1 p.2)

private def run (Q : Value → Value → Prop) [∀ x y, Decidable (Q x y)] (a b : Value) :
    Nat → Value × Value
  | 0 => (a,b)
  | n+1 => child Q (run Q a b n)

/-- A decidable leaf predicate makes the usual bad-child descent
    executable. No selection axiom or bar compactness is needed
    once this exact decision procedure is available. -/
theorem decideLeaves {a b : Value} (Q : Value → Value → Prop) [∀ x y, Decidable (Q x y)]
    (join : ∀ x y, Q x (mid x y) → Q (mid x y) y → Q x y)
    (hit : ∀ l r, GaugeBar.Branch a b l r → ∃ i, Q (l i) (r i)) : Q a b := by
  by_cases H : Q a b
  · exact H
  let p := run Q a b
  have B : GaugeBar.Branch a b (fun i => (p i).1) (fun i => (p i).2) := by
    refine ⟨rfl,rfl,?_⟩
    intro n
    change GaugeBar.Child (p n).1 (p n).2 (child Q (p n)).1 (child Q (p n)).2
    by_cases H : Q (p n).1 (mid (p n).1 (p n).2)
    · simp only [child,if_pos H]
      exact .inr ⟨rfl,rfl⟩
    · simp only [child,if_neg H]
      exact .inl ⟨rfl,rfl⟩
  have N (i : Nat) : ¬Q (p i).1 (p i).2 := by
    induction i with
    | zero => exact H
    | succ i IH =>
      change ¬Q (child Q (p i)).1 (child Q (p i)).2
      by_cases L : Q (p i).1 (mid (p i).1 (p i).2)
      · simp only [child,if_pos L]
        exact fun R => IH (join _ _ L R)
      · simp only [child,if_neg L]
        exact L
  obtain ⟨i,I⟩ := hit _ _ B
  exact False.elim (N i I)

/-- Classical full Bar is the same finite descent with proposition
    decidability supplied externally. This separates the exact
    nonconstructive ingredient from the arithmetic. -/
theorem classicalBar (a b : Value) : GaugeBar.Bar a b := by
  classical
  intro Q join hit
  exact decideLeaves Q join hit

#print axioms decideLeaves
#print axioms classicalBar
end CoefficientPole.DecidableGaugeBar0505
