import FiniteLocalChecker0505
set_option autoImplicit false
namespace CoefficientPole.FiniteCheckerDiagnostics0510
open FiniteLocalChecker0505 (Tree Forest root premises check checkForest)
universe u
variable {A : Type u}

mutual
  inductive InTree : Tree A → Tree A → Prop where
    | self (t : Tree A) : InTree t t
    | child {s a f} : InForest s f → InTree s (.node a f)
  inductive InForest : Tree A → Forest A → Prop where
    | head {s t f} : InTree s t → InForest s (.cons t f)
    | tail {s t f} : InForest s f → InForest s (.cons t f)
end

/-- A local failure checks the label together with the actual ordered
    labels of the candidate's children. -/
def localRejected (c : List A → A → Bool) : Tree A → Prop
  | .node a f => c (premises f) a=false

mutual
  def firstBad (c : List A → A → Bool) : Tree A → Option (Tree A)
    | .node a f => if c (premises f) a then firstBadForest c f else some (.node a f)
  def firstBadForest (c : List A → A → Bool) : Forest A → Option (Tree A)
    | .nil => none
    | .cons h t => match firstBad c h with
      | some s => some s
      | none => firstBadForest c t
end

mutual
  theorem found (c : List A → A → Bool) (t : Tree A) {s : Tree A} :
      firstBad c t=some s → InTree s t ∧ localRejected c s := by
    cases t with
    | node a f =>
      unfold firstBad
      cases C : c (premises f) a
      · intro E
        change some (.node a f)=some s at E
        cases E
        exact ⟨InTree.self _,C⟩
      · intro E
        change firstBadForest c f=some s at E
        have H := foundForest c f E
        exact ⟨.child H.1,H.2⟩
  theorem foundForest (c : List A → A → Bool) (f : Forest A) {s : Tree A} :
      firstBadForest c f=some s → InForest s f ∧ localRejected c s := by
    cases f with
    | nil => exact fun E => Option.noConfusion E
    | cons h t =>
      unfold firstBadForest
      cases C : firstBad c h with
      | none =>
        intro E
        have H := foundForest c t E
        exact ⟨.tail H.1,H.2⟩
      | some v =>
        intro E
        cases E
        have H := found c h C
        exact ⟨.head H.1,H.2⟩
end

private theorem optAnd {o p : Option (Tree A)} :
    ((match o with | some t => some t | none => p)=none) ↔ o=none ∧ p=none := by
  cases o with
  | none => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | some _ =>
    exact ⟨fun e => Option.noConfusion e,fun h => Option.noConfusion h.1⟩

private theorem boolAnd (a b : Bool) : (a && b)=true ↔ a=true ∧ b=true := by
  cases a <;> cases b
  · exact ⟨fun H => Bool.noConfusion H,fun H => Bool.noConfusion H.1⟩
  · exact ⟨fun H => Bool.noConfusion H,fun H => Bool.noConfusion H.1⟩
  · exact ⟨fun H => Bool.noConfusion H,fun H => Bool.noConfusion H.2⟩
  · exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

mutual
  theorem passes (c : List A → A → Bool) (t : Tree A) :
      firstBad c t=none ↔ check c t=true := by
    cases t with
    | node a f =>
      unfold firstBad check
      cases C : c (premises f) a
      · exact ⟨fun e => Option.noConfusion e,fun e => Bool.noConfusion e⟩
      · exact passesForest c f
  theorem passesForest (c : List A → A → Bool) (f : Forest A) :
      firstBadForest c f=none ↔ checkForest c f=true := by
    cases f with
    | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
    | cons h t =>
      unfold firstBadForest checkForest
      exact optAnd.trans ((and_congr (passes c h) (passesForest c t)).trans (boolAnd _ _).symm)
end

theorem diagnostic (c : List A → A → Bool) (t : Tree A) (R : check c t=false) :
    ∃ s, firstBad c t=some s ∧ InTree s t ∧ localRejected c s := by
  cases H : firstBad c t with
  | none => exact False.elim (Bool.noConfusion (R.symm.trans ((passes c t).mp H)))
  | some s => exact ⟨s,rfl,found c t H⟩

private def orderedRule (xs : List Bool) (y : Bool) : Bool :=
  match xs, y with
  | [], _ => true
  | [false,true], false => true
  | _,_ => false

def passedFixture : Tree Bool :=
  .node false (.cons (.node false .nil) (.cons (.node true .nil) .nil))

def rejectedFixture : Tree Bool :=
  .node false (.cons (.node true .nil) (.cons (.node false .nil) .nil))

def nestedFixture : Tree Bool := .node false (.cons rejectedFixture (.cons (.node true .nil) .nil))

theorem orderFixture : firstBad orderedRule passedFixture=none ∧
    firstBad orderedRule rejectedFixture=some rejectedFixture ∧
    firstBad orderedRule nestedFixture=some rejectedFixture :=
  ⟨rfl,rfl,rfl⟩

#print axioms found
#print axioms passes
#print axioms diagnostic
#print axioms orderFixture
end CoefficientPole.FiniteCheckerDiagnostics0510

