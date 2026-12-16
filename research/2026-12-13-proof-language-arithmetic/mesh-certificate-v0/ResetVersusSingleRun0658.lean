namespace ResetVersusSingleRun0658
set_option linter.constructorNameAsVariable false

inductive Start where | a | b | c deriving DecidableEq
inductive State where | dark : Start → State | bright
inductive Act where | a | b

def obs : State → Bool
  | .dark _ => false
  | .bright => true

def step : Act → State → State
  | _, .bright => .bright
  | .a, .dark .a => .bright
  | .b, .dark .b => .bright
  | _, .dark _ => .dark .a

def test (a : Act) (s : Start) : Bool := obs (step a (.dark s))

def resetCode (s : Start) : Bool × Bool := (test .a s, test .b s)

theorem resetCodeSeparates (x y : Start) : resetCode x = resetCode y → x = y := by
  cases x <;> cases y <;> decide

theorem eachPairHasATest (x y : Start) (ne : x ≠ y) :
    ∃ a, test a x ≠ test a y := by
  by_cases a : test .a x = test .a y
  · refine ⟨.b, fun b => ne (resetCodeSeparates x y (?_))⟩
    change (test .a x, test .b x) = (test .a y, test .b y)
    rw [a,b]
  · exact ⟨.a,a⟩

inductive Strategy where
  | answer : Start → Strategy
  | probe : Act → Strategy → Strategy → Strategy

def run : Strategy → State → Start
  | .answer s, _ => s
  | .probe a dark bright, s =>
    let u := step a s
    if obs u then run bright u else run dark u

/-- Each first action permanently merges a different pair of starts. -/
theorem noSingleCopyStrategy (s : Strategy) :
    ¬ (∀ x, run s (.dark x) = x) := by
  intro H
  cases s with
  | answer v => exact Start.noConfusion ((H .a).symm.trans (H .b))
  | probe a dark bright =>
    cases a with
    | a =>
      have e : run (.probe .a dark bright) (.dark .b) =
          run (.probe .a dark bright) (.dark .c) := rfl
      exact Start.noConfusion ((H .b).symm.trans (e.trans (H .c)))
    | b =>
      have e : run (.probe .b dark bright) (.dark .a) =
          run (.probe .b dark bright) (.dark .c) := rfl
      exact Start.noConfusion ((H .a).symm.trans (e.trans (H .c)))

theorem neitherSingleTestInjective (a : Act) : ∃ x y, x ≠ y ∧ test a x = test a y := by
  cases a with
  | a => exact ⟨.b,.c,by decide,rfl⟩
  | b => exact ⟨.a,.c,by decide,rfl⟩

#print axioms resetCodeSeparates
#print axioms eachPairHasATest
#print axioms noSingleCopyStrategy
#print axioms neitherSingleTestInjective
end ResetVersusSingleRun0658
