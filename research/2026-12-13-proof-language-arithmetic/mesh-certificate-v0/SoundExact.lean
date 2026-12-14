import EndpointTransfer
set_option autoImplicit false
namespace BandNames
universe u v w
variable {Q : Type u} {I : Type v} {J : Type w} [LT Q] [LE Q]
variable (A : Family Q I) (B : Family Q J)

theorem sound_iff (dual : ∀ a b : Q, a≤b ↔ ¬b<a)
    (selfA : Compatible A A) (locA : Located A) :
    (∀ p, (Lower B p → Lower A p) ∧ (Upper B p → Upper A p)) ↔ Compatible A B :=
  ⟨recognize_endpoints A B dual selfA, fun h =>
    transfer_endpoints B A (fun a b => (dual a b).mp)
      (fun j i => ⟨(h i j).2,(h i j).1⟩) locA⟩

theorem exact_iff (dual : ∀ a b : Q, a≤b ↔ ¬b<a)
    (selfA : Compatible A A) (locA : Located A) :
    (∀ p, (Lower A p ↔ Lower B p) ∧ (Upper A p ↔ Upper B p)) ↔
    Compatible A B ∧ Located B := by
  constructor
  · intro eq
    refine ⟨recognize_endpoints A B dual selfA (fun p => ⟨(eq p).1.mpr,(eq p).2.mpr⟩),?_⟩
    intro p q h
    exact Or.imp (eq p).1.mp (eq q).2.mp (locA p q h)
  · rintro ⟨h,locB⟩
    exact (equal_name_minimal A B dual selfA locA locB).mpr h

#print axioms sound_iff
#print axioms exact_iff
end BandNames
