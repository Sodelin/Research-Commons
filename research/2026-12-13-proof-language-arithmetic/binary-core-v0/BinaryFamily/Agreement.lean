import BinaryFamily.Body

namespace FreeProofAction
inductive Match : Body → Body → Prop where
  | empty : Match .x .x
  | step : Match a b → Match (.app a) (.app b)

theorem matchSelf (t : Body) : Match t t := by
  induction t with
  | x => exact .empty
  | app t ih => exact .step ih

theorem spliceMatch {a b c d : Body} (h : Match a b) (j : Match c d) :
    Match (splice a c) (splice b d) := by
  induction h with
  | empty => exact j
  | step h ih => exact .step ih

theorem substituteMatch {a b c d : Body} (h : Match a b) (j : Match c d) :
    Match (substituteArrow a c) (substituteArrow b d) := by
  induction h with
  | empty => exact .empty
  | step h ih => exact spliceMatch j ih

/-- A phrase is consumed one constructor at a time; no new arithmetic
    operation or equality premise appears in the passing rules. -/
inductive Pass : Body → Body → Body → Prop where
  | stop : Pass .x seed seed
  | next : Pass phrase seed output → Pass (.app phrase) seed (.app output)

theorem passSplice (a b : Body) : Pass a b (splice a b) := by
  induction a with
  | x => exact .stop
  | app a ih => exact .next ih

theorem passRespects {a b s t u v : Body} (h : Match a b) (seeds : Match s t)
    (p : Pass a s u) (q : Pass b t v) : Match u v := by
  induction h generalizing u v with
  | empty => cases p; cases q; exact seeds
  | step h ih =>
    cases p with
    | next p =>
      cases q with
      | next q => exact .step (ih p q)

theorem passCompose {a b s t u : Body} (first : Pass b s t)
    (next : Pass a t u) : Pass (splice a b) s u := by
  induction next with
  | stop => exact first
  | next p ih => exact .next (ih first)

/-- Fusion expressed entirely as passing judgments, without a splice symbol
    in the theorem's signature. -/
theorem passFusion {a b c s t u : Body} (join : Pass a b c)
    (first : Pass b s t) (next : Pass a t u) : Pass c s u := by
  induction join generalizing u with
  | stop => cases next; exact first
  | next p ih =>
    cases next with
    | next q => exact .next (ih first q)

/-- Optional Lean equality adapter, not used by the intrinsic results. -/
theorem match_eq_iff (a b : Body) : Match a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | empty => rfl
    | step h ih => exact congrArg Body.app ih
  · intro h
    subst b
    exact matchSelf a

#print axioms spliceMatch
#print axioms substituteMatch
#print axioms passRespects
#print axioms passFusion
#print axioms passCompose
#print axioms match_eq_iff
end FreeProofAction
