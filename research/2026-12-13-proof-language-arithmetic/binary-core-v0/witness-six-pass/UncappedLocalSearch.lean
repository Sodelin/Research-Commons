import Init
namespace SearchFromPointwise

/-- The only search edge advances immediately after a failed test. -/
def Next (P : Nat → Prop) (later now : Nat) : Prop :=
  later=now+1 ∧ ¬P now

theorem accessible_from_hit (P : Nat → Prop) (d i : Nat) (hit : P (i+d)) :
    Acc (Next P) i := by
  induction d generalizing i with
  | zero =>
    apply Acc.intro i
    rintro j ⟨_,bad⟩
    exact False.elim (bad hit)
  | succ d ih =>
    apply Acc.intro i
    rintro j ⟨rfl,_⟩
    apply ih
    simpa only [Nat.add_succ,Nat.succ_add] using hit

theorem accessible_at_zero (P : Nat → Prop) (someHit : ∃ i, P i) :
    Acc (Next P) 0 := by
  obtain ⟨i,h⟩ := someHit
  exact accessible_from_hit P i 0 (by simpa only [Nat.zero_add] using h)

structure FirstHit (P : Nat → Prop) (i : Nat) where
  index : Nat
  atLeast : i≤index
  hit : P index
  noneEarlier : ∀ j, i≤j → j<index → ¬P j

abbrev Searchable (P : Nat→Prop) := {i // Acc (Next P) i}

def LiftedNext (P : Nat→Prop) (y x : Searchable P) : Prop := Next P y.val x.val

theorem lift_accessible (P : Nat→Prop) (i : Nat) (a : Acc (Next P) i) :
    Acc (LiftedNext P) (⟨i,a⟩ : Searchable P) := by
  induction a with
  | intro j smaller ih =>
    apply Acc.intro
    rintro ⟨k,p⟩ h
    exact ih k h

theorem search_wf (P : Nat→Prop) : WellFounded (LiftedNext P) :=
  ⟨fun i => lift_accessible P i.val i.property⟩

local instance (P : Nat→Prop) : WellFoundedRelation (Searchable P) :=
  ⟨LiftedNext P,search_wf P⟩

def firstOnSearchable (P : Nat → Prop) (dec : ∀ i, Decidable (P i))
    (j : Searchable P) : FirstHit P j.val :=
  match dec j.val with
  | isTrue h =>
    ⟨j.val,Nat.le_refl j.val,h,fun k h₁ h₂ => False.elim ((Nat.not_lt_of_ge h₁) h₂)⟩
  | isFalse h =>
    let edge : Next P (j.val+1) j.val := ⟨rfl,h⟩
    let later := firstOnSearchable P dec ⟨j.val+1,j.property.inv edge⟩
    ⟨later.index,Nat.le_trans (Nat.le_succ j.val) later.atLeast,later.hit,fun k lo hi =>
      match Nat.lt_or_eq_of_le lo with
      | Or.inl lt => later.noneEarlier k (Nat.succ_le_of_lt lt) hi
      | Or.inr eq => eq ▸ h⟩
termination_by j
decreasing_by exact edge

def firstOnAcc (P : Nat → Prop) (dec : ∀ i, Decidable (P i))
    (i : Nat) (a : Acc (Next P) i) : FirstHit P i :=
  firstOnSearchable P dec ⟨i,a⟩

/-- One common search recipe, with proof-only pointwise coverage; no
    uniform numeric cap, selected indices or classical choice supplied. -/
def firstFromExists (P : Nat → Prop) (dec : ∀ i, Decidable (P i))
    (coverage : ∃ i, P i) : FirstHit P 0 :=
  firstOnAcc P dec 0 (accessible_at_zero P coverage)

def commonSelection {A B : Type} (R : A→B→Prop) (enumerate : Nat→A)
    (dec : ∀ y i, Decidable (R (enumerate i) y))
    (covers : ∀ y, ∃ i, R (enumerate i) y) (y : B) : {x : A // R x y} :=
  let w := firstFromExists (fun i => R (enumerate i) y) (dec y) (covers y)
  ⟨enumerate w.index, w.hit⟩

theorem common_selection_graph {A B : Type} (R : A→B→Prop) (enumerate : Nat→A)
    (dec : ∀ y i, Decidable (R (enumerate i) y))
    (covers : ∀ y, ∃ i, R (enumerate i) y) :
    ∃ f : B→A, ∀ y, R (f y) y :=
  ⟨fun y => (commonSelection R enumerate dec covers y).val,
    fun y => (commonSelection R enumerate dec covers y).property⟩

/-- A representation can cover only up to Match, provided that Match can
    be transported through the inverse test. No object equality is required. -/
theorem indexedCoverage {A B : Type} (R : A→B→Prop) (M : A→A→Prop)
    (enumerate : Nat→A) (transfer : ∀ ⦃u v y⦄, M u v → R v y → R u y)
    (enumerated : ∀ x, ∃ i, M (enumerate i) x)
    (onto : ∀ y, ∃ x, R x y) : ∀ y, ∃ i, R (enumerate i) y := by
  intro y
  obtain ⟨x,h⟩ := onto y
  obtain ⟨i,m⟩ := enumerated x
  exact ⟨i,transfer m h⟩

inductive SameSignal : Bool→Bool→Prop
  | low : SameSignal false false
  | high : SameSignal true true

theorem function_not_constant :
    (∀ y, ∃ x, SameSignal x y) ∧ (∃ f : Bool→Bool, ∀ y, SameSignal (f y) y) ∧
      ¬ (∃ x, ∀ y, SameSignal x y) := by
  have self : ∀ y, SameSignal y y := by
    intro y
    cases y
    · exact .low
    · exact .high
  refine ⟨fun y => ⟨y,self y⟩, ⟨id,self⟩,?_⟩
  rintro ⟨x,all⟩
  cases x
  · cases all true
  · cases all false

def sampleHit : FirstHit (fun i => 13≤i) 0 :=
  firstFromExists (fun i => 13≤i) (fun _ => inferInstance) ⟨13,Nat.le_refl _⟩

#eval sampleHit.index

#print axioms accessible_from_hit
#print axioms firstOnAcc
#print axioms firstFromExists
#print axioms commonSelection
#print axioms common_selection_graph
#print axioms indexedCoverage
#print axioms function_not_constant
end SearchFromPointwise
