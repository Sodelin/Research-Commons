import Init
set_option autoImplicit false
namespace CoefficientPole.FiniteLocalChecker0505
universe u
variable {A : Type u}

mutual
  inductive Tree (A : Type u) where
    | node : A → Forest A → Tree A
  inductive Forest (A : Type u) where
    | nil : Forest A
    | cons : Tree A → Forest A → Forest A
end

def root : Tree A → A
  | .node a _ => a

def premises : Forest A → List A
  | .nil => []
  | .cons h t => root h :: premises t

/- A certificate is finite syntax supplied by the caller. Testing an
    ordered premise list is not a search over possible certificates. -/
mutual
  def check (c : List A → A → Bool) : Tree A → Bool
    | .node a kids => c (premises kids) a && checkForest c kids
  def checkForest (c : List A → A → Bool) : Forest A → Bool
    | .nil => true
    | .cons h t => check c h && checkForest c t
end

mutual
  def Valid (R : List A → A → Prop) : Tree A → Prop
    | .node a kids => R (premises kids) a ∧ ValidForest R kids
  def ValidForest (R : List A → A → Prop) : Forest A → Prop
    | .nil => True
    | .cons h t => Valid R h ∧ ValidForest R t
end

private theorem boolAnd (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b
  · exact ⟨fun H => Bool.noConfusion H,fun H => Bool.noConfusion H.1⟩
  · exact ⟨fun H => Bool.noConfusion H,fun H => Bool.noConfusion H.1⟩
  · exact ⟨fun H => Bool.noConfusion H,fun H => Bool.noConfusion H.2⟩
  · exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => rfl⟩

mutual
  theorem correct (R : List A → A → Prop) (c : List A → A → Bool)
      (H : ∀ xs y, c xs y = true ↔ R xs y) (t : Tree A) :
      check c t = true ↔ Valid R t :=
    match t with
    | .node a kids => (boolAnd _ _).trans (and_congr (H (premises kids) a) (correctForest R c H kids))
  theorem correctForest (R : List A → A → Prop) (c : List A → A → Bool)
      (H : ∀ xs y, c xs y = true ↔ R xs y) (t : Forest A) :
      checkForest c t = true ↔ ValidForest R t :=
    match t with
    | .nil => ⟨fun _ => True.intro,fun _ => rfl⟩
    | .cons h t => (boolAnd _ _).trans (and_congr (correct R c H h) (correctForest R c H t))
end

/-- Decidable rules induce a terminating validator on any proposed
    finite certificate. No decision procedure for derivability follows. -/
def validate (R : List A → A → Prop) [∀ xs y, Decidable (R xs y)] (t : Tree A) : Bool :=
  check (fun xs y => decide (R xs y)) t

theorem validateCorrect (R : List A → A → Prop) [∀ xs y, Decidable (R xs y)] (t : Tree A) :
    validate R t = true ↔ Valid R t :=
  correct R (fun xs y => decide (R xs y)) (fun _ _ => ⟨of_decide_eq_true,decide_eq_true⟩) t

def validDecidable (R : List A → A → Prop) [∀ xs y, Decidable (R xs y)] (t : Tree A) :
    Decidable (Valid R t) :=
  if H : validate R t = true then
    isTrue ((validateCorrect R t).mp H)
  else
    isFalse (fun V => H ((validateCorrect R t).mpr V))

def Closed (R : List A → A → Prop) (P : A → Prop) : Prop :=
  ∀ xs y, R xs y → (∀ x, x ∈ xs → P x) → P y

mutual
  theorem rootSound {R : List A → A → Prop} {P : A → Prop} (C : Closed R P)
      (t : Tree A) (H : Valid R t) : P (root t) := by
    cases t with
    | node a ks =>
      exact C (premises ks) a H.1 (forestSound C ks H.2)
  theorem forestSound {R : List A → A → Prop} {P : A → Prop} (C : Closed R P)
      (f : Forest A) (H : ValidForest R f) : ∀ x, x ∈ premises f → P x := by
    cases f with
    | nil => exact fun _ E => False.elim (List.not_mem_nil E)
    | cons h t =>
      intro x X
      cases X with
      | head => exact rootSound C h H.1
      | tail _ E => exact forestSound C t H.2 x E
end

theorem acceptedSound {R : List A → A → Prop} [∀ xs y, Decidable (R xs y)]
    {P : A → Prop} (C : Closed R P) {t : Tree A} (H : validate R t = true) :
    P (root t) :=
  rootSound C t ((validateCorrect R t).mp H)

/-- A sound but incomplete grammar can have no certificates even for
    True. Thus absence of a certificate is not semantic negation. -/
theorem rejectionBoundary :
    (∀ t : Tree Unit, check (fun _ _ => false) t = false) ∧ True := by
  refine ⟨?_,True.intro⟩
  intro t
  cases t
  rfl

#print axioms correct
#print axioms validateCorrect
#print axioms acceptedSound
#print axioms rejectionBoundary
end CoefficientPole.FiniteLocalChecker0505

