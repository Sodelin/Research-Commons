import ActionPrimes
set_option autoImplicit false
namespace FreeProofAction.ActionPrimes

def Period (d : Body) (P : Body → Prop) := ∀ v, P v ↔ P (splice d v)
variable {d n v u : Body} {P : Body → Prop}

-- Use two implication tests rather than decidability or double-negation.
-- No recursive case analysis or arithmetic is needed for this argument.
theorem all_contexts (h : Labels d n) (p : Period d P) : Period n P := by
  intro v
  have f := h (fun t => P v → P (splice t v)) (by
    intro t
    change (P v → P (splice t v)) ↔ (P v → P (splice (splice d t) v))
    rw [splice_assoc]
    exact ⟨fun b c => (p _).mp (b c),fun b c => (p _).mpr (b c)⟩) (fun e => e)
  have g := h (fun t => P (splice t v) → P v) (by
    intro t
    change (P (splice t v) → P v) ↔ (P (splice (splice d t) v) → P v)
    rw [splice_assoc]
    exact ⟨fun b c => b ((p _).mpr c),fun b c => b ((p _).mp c)⟩) (fun e => e)
  exact ⟨f,g⟩

theorem compose (h : Labels d u) (g : Labels d v) : Labels d (splice u v) :=
  fun P p z => (all_contexts h p v).mp (g P p z)

theorem cancel (h : Labels d u) : Labels d (splice u v) ↔ Labels d v :=
  ⟨fun t P p z => (all_contexts h p v).mpr (t P p z),compose h⟩

theorem transitive (h : Labels d u) (g : Labels u v) : Labels d v :=
  fun P p z => g P (all_contexts h p) z

-- Euclidean splice reduction follows for the already checked GCD.
theorem euclidean (u v : Body) :
    bodyGCD u (splice u v) = bodyGCD u v := by
  apply factors_targets_ext_body
  intro d
  apply (bodyGCD_dvd_iff _ _ _).trans
  apply Iff.trans _ (bodyGCD_dvd_iff _ _ _).symm
  exact ⟨fun ⟨p,q⟩ => ⟨p,detect ((cancel (restrict (propagate p))).mp
    (restrict (propagate q)))⟩,
    fun ⟨p,q⟩ => ⟨p,detect (compose (restrict (propagate p)) (restrict (propagate q)))⟩⟩

#print axioms all_contexts
#print axioms compose
#print axioms cancel
#print axioms transitive
#print axioms euclidean
end FreeProofAction.ActionPrimes
