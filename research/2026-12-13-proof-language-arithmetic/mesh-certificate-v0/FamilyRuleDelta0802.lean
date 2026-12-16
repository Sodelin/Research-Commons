import FamilyRouteAudit0755

namespace FamilyRuleDelta0802
open RuleReplay0731

/-- A patch does not copy the retained rule payload. It names a parent, a retention
condition, and a separate finite rule schema. This is not a source-file patch. -/
def extend {J : Type} (parent added : Language J) (keep : parent.Rule → Prop) : Language J where
  Rule := Sum {r : parent.Rule // keep r} added.Rule
  count
    | .inl r => parent.count r.val
    | .inr r => added.count r
  premise
    | .inl r => parent.premise r.val
    | .inr r => added.premise r
  result
    | .inl r => parent.result r.val
    | .inr r => added.result r

/-- The certificate for a reconstructed child is exactly the two missing pieces:
replay of retained parent rules and replay of the locally declared rules. -/
theorem replay_iff_delta {J K : Type} (parent added : Language J)
    (keep : parent.Rule → Prop) (target : Language K) (decode : J → K) :
    Lift (extend parent added keep) target decode ↔
    ((∀ r, keep r →
      Derives target (premiseImage parent decode r) (decode (parent.result r))) ∧
     (∀ r, Derives target (premiseImage added decode r) (decode (added.result r)))) := by
  rw [replay_iff_rulepack]
  constructor
  · intro h
    exact ⟨fun r hr => h (.inl ⟨r,hr⟩),fun r => h (.inr r)⟩
  · rintro ⟨hp,ha⟩ (⟨r,hr⟩ | r)
    · exact hp r hr
    · exact ha r

/-- A proof issued under a larger parent selection is never silently reused under
a smaller one. A positive return requires evidence that flips the inclusion. -/
theorem narrower_child_lifts {J : Type} (parent added : Language J)
    (keepSmall keepLarge : parent.Rule → Prop)
    (h : ∀ r, keepSmall r → keepLarge r) :
    Lift (extend parent added keepSmall) (extend parent added keepLarge) id := by
  apply (replay_iff_rulepack _ _ _).mpr
  intro r
  cases r with
  | inl rr =>
    exact Derives.apply (L := extend parent added keepLarge) (Sum.inl ⟨rr.val,h _ rr.property⟩) (fun i => .assume ⟨i,rfl⟩)
  | inr rr => exact Derives.apply (L := extend parent added keepLarge) (Sum.inr rr) (fun i => .assume ⟨i,rfl⟩)

def core : Language Bool where
  Rule := Unit
  count := fun _ => 0
  premise := fun _ i => Fin.elim0 i
  result := fun _ => false

def added : Language Bool where
  Rule := Unit
  count := fun _ => 1
  premise := fun _ _ => false
  result := fun _ => true

def enabled : Language Bool := extend core added (fun _ => True)
def withdrawn : Language Bool := extend core added (fun _ => False)

theorem derivedOnce : Derives enabled (fun _ => False) true := by
  refine Derives.apply (L := enabled) (G := fun _ => False) (Sum.inr ()) ?_
  intro _
  exact Derives.apply (L := enabled) (G := fun _ => False) (Sum.inl ⟨(),True.intro⟩) (fun i => Fin.elim0 i)

theorem noAfterWithdrawal (x : Bool) : ¬ Derives withdrawn (fun _ => False) x := by
  intro d
  induction d with
  | assume h => exact h
  | apply r _ ih =>
    cases r with
    | inl rr => exact rr.property
    | inr _ => exact ih ⟨0,Nat.zero_lt_succ 0⟩

theorem cannotReuseUnchanged : ¬ Lift enabled withdrawn id := by
  intro h
  have r := h (fun _ => False) true derivedOnce
  have p : Derives withdrawn (fun _ => False) true :=
    substitute _ _ _ (fun _ ⟨_,bad,_⟩ => False.elim bad) r
  exact noAfterWithdrawal true p

#print axioms replay_iff_delta
#print axioms narrower_child_lifts
#print axioms cannotReuseUnchanged
end FamilyRuleDelta0802
