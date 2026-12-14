import Init
set_option autoImplicit false
namespace ReciprocalCore
universe u v
variable {Value : Type u} {Probe : Type v}

-- The hypotheses only describe what the order reversal does at probes.
-- No multiplication, division, or ordered field is required here.
theorem transfer (below : Value → Value → Prop) (invert : Value → Value)
    (benchmark : Probe → Value) (x : Value)
    (reverseAt : ∀ i, below x (invert (benchmark i)) ↔ below (benchmark i) (invert x)) :
    (∀ i, below x (invert (benchmark i))) ↔ (∀ i, below (benchmark i) (invert x)) :=
  ⟨fun h i => (reverseAt i).mp (h i), fun h i => (reverseAt i).mpr (h i)⟩

#print axioms transfer
end ReciprocalCore
