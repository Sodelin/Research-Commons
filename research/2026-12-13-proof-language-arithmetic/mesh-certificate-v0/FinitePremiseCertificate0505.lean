set_option autoImplicit false
namespace FinitePremiseCertificate0505

universe u

/-- Only actual membership in this finite premise list is required:
    no global bound on arity and no extra premise selection function. -/
abbrev Has {A : Type u} (x : A) (premises : List A) : Prop := x ∈ premises

inductive Derives {A : Type u} (Seed : A → Prop) (Rule : List A → A → Prop) : A → Prop where
  | seed {x} : Seed x → Derives Seed Rule x
  | step {premises x} : Rule premises x →
      (∀ p, Has p premises → Derives Seed Rule p) → Derives Seed Rule x

def Closed {A : Type u} (Seed : A → Prop) (Rule : List A → A → Prop)
    (Candidate : A → Prop) : Prop :=
  (∀ x, Seed x → Candidate x) ∧
  (∀ premises x, Rule premises x → (∀ p, Has p premises → Candidate p) → Candidate x)

theorem sound {A : Type u} {Seed : A → Prop} {Rule : List A → A → Prop}
    {C : A → Prop} (HC : Closed Seed Rule C) {x : A} (H : Derives Seed Rule x) : C x := by
  induction H with
  | seed S => exact HC.1 _ S
  | step R _ IH => exact HC.2 _ _ R IH

theorem derivesClosed {A : Type u} (Seed : A → Prop) (Rule : List A → A → Prop) :
    Closed Seed Rule (Derives Seed Rule) :=
  ⟨fun _ S => .seed S,fun _ _ R H => .step R H⟩

/-- Every finite derivation holds in every closed candidate, and the
    derivable facts themselves are the least such candidate. -/
theorem iffEveryClosed {A : Type u} {Seed : A → Prop} {Rule : List A → A → Prop}
    {x : A} : Derives Seed Rule x ↔ ∀ C, Closed Seed Rule C → C x :=
  ⟨fun D _ HC => sound HC D,fun D => D _ (derivesClosed Seed Rule)⟩

theorem nullary {A : Type u} {Seed : A → Prop} {Rule : List A → A → Prop}
    {x : A} (H : Rule [] x) : Derives Seed Rule x :=
  .step H (fun _ P => False.elim (List.not_mem_nil P))

/-- Eliminate the two actual list-membership constructors without
    rewriting propositions or asking for decidable equality of facts. -/
theorem onTwo {A : Type u} {C : A → Prop} {a b : A} (HA : C a) (HB : C b) :
    ∀ p, Has p [a,b] → C p := by
  intro _ H
  cases H with
  | head => exact HA
  | tail _ T =>
    cases T with
    | head => exact HB
    | tail _ E => cases E

namespace Fixture

inductive Node where
  | gate | inputL | inputR | readyL | readyR | result
open Node

inductive Seed (L R : Prop) : Node → Prop where
  | left : L → Seed L R inputL
  | right : R → Seed L R inputR

inductive Rule : List Node → Node → Prop where
  | enable : Rule [] gate
  | prepL : Rule [gate,inputL] readyL
  | prepR : Rule [gate,inputR] readyR
  | combine : Rule [readyL,readyR] result

def Truth (L R : Prop) : Node → Prop
  | gate => True
  | inputL | readyL => L
  | inputR | readyR => R
  | result => L ∧ R

theorem candidateClosed (L R : Prop) : Closed (Seed L R) Rule (Truth L R) := by
  constructor
  · intro x H
    cases H with
    | left h => exact h
    | right h => exact h
  · intro premises x H P
    cases H with
    | enable => exact True.intro
    | prepL => exact P inputL (.tail gate (.head []))
    | prepR => exact P inputR (.tail gate (.head []))
    | combine => exact ⟨P readyL (.head [readyR]),P readyR (.tail readyL (.head []))⟩

theorem resultIff (L R : Prop) : Derives (Seed L R) Rule result ↔ L ∧ R := by
  constructor
  · exact sound (candidateClosed L R)
  · rintro ⟨H,K⟩
    have G : Derives (Seed L R) Rule gate := nullary Rule.enable
    have A : Derives (Seed L R) Rule readyL :=
      .step Rule.prepL (onTwo G (.seed (.left H)))
    have B : Derives (Seed L R) Rule readyR :=
      .step Rule.prepR (onTwo G (.seed (.right K)))
    exact .step Rule.combine (onTwo A B)

theorem missingLeft {L R : Prop} (N : ¬L) : ¬Derives (Seed L R) Rule result :=
  fun D => N ((resultIff L R).mp D).1

theorem missingRight {L R : Prop} (N : ¬R) : ¬Derives (Seed L R) Rule result :=
  fun D => N ((resultIff L R).mp D).2

#print axioms resultIff
#print axioms missingLeft
#print axioms missingRight
end Fixture

#print axioms sound
#print axioms iffEveryClosed
#print axioms nullary
end FinitePremiseCertificate0505

