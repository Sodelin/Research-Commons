import Std

namespace DepthCertificate

inductive Reaches {V : Type} (adj : V → V → Prop) (root : V) : V → Prop where
  | base : Reaches adj root root
  | step {v w : V} : adj v w → Reaches adj root w → Reaches adj root v

/-- A local strictly decreasing depth certificate connects every active vertex to the root.
    For an undirected support predicate this certifies weak connectivity of a flow. -/
theorem depth_connects {V : Type} (adj : V → V → Prop) (root : V)
    (active : V → Prop) (depth : V → Nat)
    (successor : ∀ v, active v → v ≠ root →
      ∃ w, active w ∧ adj v w ∧ depth w < depth v) :
    ∀ v, active v → Reaches adj root v := by
  have walk : ∀ n, ∀ v, active v → depth v ≤ n → Reaches adj root v := by
    intro n
    induction n with
    | zero =>
      intro v hv hdepth
      by_cases hr : v = root
      · subst v
        exact .base
      · obtain ⟨w, _, _, hw⟩ := successor v hv hr
        omega
    | succ n ih =>
      intro v hv hdepth
      by_cases hr : v = root
      · subst v
        exact .base
      · obtain ⟨w, hw, hadj, hd⟩ := successor v hv hr
        exact .step hadj (ih w hw (by omega))
  intro v hv
  exact walk (depth v) v hv (Nat.le_refl _)

#print axioms depth_connects
end DepthCertificate
