import Init

namespace WitnessReuse

/-- Evidence already supplied for a single input, where each witness is
    passed into a consumer. Both directions are pure deduction. -/
def Supplied {A : Type} (R : A → Prop) : Prop := ∃ x, R x

def Eliminates {A : Type} (R : A → Prop) : Prop :=
  ∀ goal : Prop, (∀ x, R x → goal) → goal

theorem evidence_iff_eliminator {A : Type} (R : A → Prop) :
    Supplied R ↔ Eliminates R :=
  ⟨fun ⟨x,h⟩ _ consume => consume x h,
    fun run => run (Supplied R) (fun x hx => ⟨x,hx⟩)⟩

/-- Removing explicit witness construction from notation does not remove
    a coverage premise: it is equivalent to the existence statement. -/
theorem coverage_iff_eliminators {I A : Type} (R : I → A → Prop) :
    (∀ i, Supplied (R i)) ↔ (∀ i, Eliminates (R i)) :=
  ⟨fun cover i => (evidence_iff_eliminator _).mp (cover i),
    fun run i => (evidence_iff_eliminator _).mpr (run i)⟩

/-- Keeping the eliminator in data, rather than Prop, really can generate
    a typed certificate, by self-interpreting at the certificate type. -/
def Reusable {A : Type} (R : A → Prop) : Type 1 :=
  (Goal : Type) → ((x : A) → R x → Goal) → Goal

def extract {A : Type} {R : A → Prop} (run : Reusable R) : {x : A // R x} :=
  run {x : A // R x} (fun x hx => ⟨x,hx⟩)

def relay {A : Type} {R : A → Prop} (cert : {x : A // R x}) : Reusable R :=
  fun _ consume => consume cert.val cert.property

theorem extract_relay {A : Type} {R : A → Prop} (cert : {x : A // R x}) :
    extract (relay cert) = cert := rfl

/- No claim that arbitrary consumers are parametric: exact data
    recovery needs only the round trip in the direction above. -/
#print axioms evidence_iff_eliminator
#print axioms coverage_iff_eliminators
#print axioms extract
#print axioms extract_relay
end WitnessReuse
