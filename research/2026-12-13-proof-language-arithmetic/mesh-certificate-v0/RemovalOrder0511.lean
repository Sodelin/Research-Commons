import FinitePremiseCertificate0505
set_option autoImplicit false
namespace RemovalOrder0511
open FinitePremiseCertificate0505
universe u
variable {A : Type u} {S T : A → Prop} {R : List A → A → Prop}

/-- Exact change-of-basis criterion. No chosen assignment of proof trees. -/
theorem transports :
    (∀ x, S x → Derives T R x) ↔ (∀ x, Derives S R x → Derives T R x) :=
  ⟨fun recover _ d => sound
    (C := Derives T R) (Seed := S) (Rule := R)
    ⟨recover,fun _ _ r h => .step r h⟩ d,
   fun lift x s => lift x (.seed s)⟩

namespace Star
variable {I : Type u}
/-- A leaf roster; the actual list need not be sorted or duplicate-free. -/
inductive Rule (xs : List (Option I)) : List (Option I) → Option I → Prop where
  | unpack (i : I) : Rule xs [none] (some i)
  | pack : Rule xs xs none

def Enough (xs : List (Option I)) (s : Option I → Prop) :=
  ∀ x, Derives s (Rule xs) x

theorem hub {xs : List (Option I)} {s : Option I → Prop} (hs : s none) :
    Enough xs s := by
  intro x
  cases x with
  | none => exact .seed hs
  | some i =>
    apply Derives.step (Rule.unpack i)
    intro y m
    cases m with
    | head => exact .seed hs
    | tail _ p => cases p

theorem leaves {xs : List (Option I)} {s : Option I → Prop}
    (only : ∀ x, x ∈ xs → ∃ i, x = some i) (hs : ∀ i, s (some i)) :
    Enough xs s := by
  intro x
  cases x with
  | none =>
    apply Derives.step Rule.pack
    intro p m
    obtain ⟨i,rfl⟩ := only p m
    exact .seed (hs i)
  | some i => exact .seed (hs i)

/-- Each missing leaf i holds the hub and itself out of a closed candidate. -/
theorem trapped {xs : List (Option I)} {s : Option I → Prop}
    (cover : ∀ i : I, some i ∈ xs) (absent : ¬ s none) (h : Enough xs s) :
    ∀ i, s (some i) := by
  intro i
  let C : Option I → Prop := fun x => s x ∨ s (some i)
  have closed : Closed s (Rule xs) C := by
    refine ⟨fun _ a => .inl a,?_⟩
    intro ps x r v
    cases r with
    | unpack j =>
      exact (v none (.head [])).elim (fun a => False.elim (absent a)) Or.inr
    | pack => exact .inr ((v (some i) (cover i)).elim id id)
  exact (sound closed (h (some i))).elim id id

theorem minimalLeaves {xs : List (Option I)}
    (only : ∀ x, x ∈ xs → ∃ i, x = some i)
    (cover : ∀ i : I, some i ∈ xs) {s : Option I → Prop} (absent : ¬s none) :
    Enough xs s ↔ ∀ i, s (some i) :=
  ⟨trapped cover absent, leaves only⟩

/-- Both outcomes of one-at-a-time elimination from the full set:
    retain the hub alone, or delete the hub and get stuck with both leaves. -/
theorem exampleTwo :
    let xs := [some false, some true]
    (Enough xs (fun x => x = none ∨ x = some true)) ∧
    (Enough xs (fun x => x = none)) ∧
    (Enough xs (fun x => x ≠ none)) ∧
    (¬Enough xs (fun x => x = some true)) ∧
    (¬Enough xs (fun x => x = some false)) := by
  intro xs
  have cov : ∀ i : Bool, some i ∈ xs := by
    intro i
    cases i
    · exact .head _
    · exact .tail _ (.head _)
  have only : ∀ x, x ∈ xs → ∃ i, x = some i :=
    onTwo (C := fun x => ∃ i, x = some i) ⟨false,rfl⟩ ⟨true,rfl⟩
  refine ⟨hub (.inl rfl),hub rfl,leaves only (fun _ e => nomatch e),?_,?_⟩
  · intro h
    have e := trapped cov (fun e => nomatch e) h false
    cases e
  · intro h
    have e := trapped cov (fun e => nomatch e) h true
    cases e
#print axioms minimalLeaves
#print axioms exampleTwo
end Star
#print axioms transports
end RemovalOrder0511
