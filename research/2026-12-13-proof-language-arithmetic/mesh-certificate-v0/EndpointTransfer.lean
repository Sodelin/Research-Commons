import BandNames
set_option autoImplicit false
namespace BandNames
universe u v w
variable {Q : Type u} {I : Type v} {J : Type w} [LT Q] [LE Q]
variable (A : Family Q I) (B : Family Q J)

theorem transfer_endpoints (safe : ∀ a b : Q, a≤b → b<a → False)
    (cross : Compatible A B) (locB : Located B) (p : Q) :
    (Lower A p → Lower B p) ∧ (Upper A p → Upper B p) := by
  constructor
  · rintro ⟨i,h⟩
    rcases locB p (A.low i) h with yes|⟨j,no⟩
    · exact yes
    · exact False.elim (safe _ _ (cross i j).1 no)
  · rintro ⟨i,h⟩
    rcases locB (A.high i) p h with ⟨j,no⟩|yes
    · exact False.elim (safe _ _ (cross i j).2 no)
    · exact yes

theorem recognize_endpoints (dual : ∀ a b : Q, a≤b ↔ ¬b<a)
    (selfA : Compatible A A)
    (tests : ∀ p, (Lower B p → Lower A p) ∧ (Upper B p → Upper A p)) :
    Compatible A B := by
  intro i j
  constructor
  · apply (dual _ _).mpr
    intro h
    obtain ⟨k,no⟩ := (tests _).2 ⟨j,h⟩
    exact (dual _ _).mp (selfA i k).1 no
  · apply (dual _ _).mpr
    intro h
    obtain ⟨k,no⟩ := (tests _).1 ⟨j,h⟩
    exact (dual _ _).mp (selfA i k).2 no

theorem equal_name_minimal (dual : ∀ a b : Q, a≤b ↔ ¬b<a)
    (selfA : Compatible A A) (locA : Located A) (locB : Located B) :
    (∀ p, (Lower A p ↔ Lower B p) ∧ (Upper A p ↔ Upper B p)) ↔ Compatible A B := by
  constructor
  · intro eq
    exact recognize_endpoints A B dual selfA (fun p => ⟨(eq p).1.mpr,(eq p).2.mpr⟩)
  · intro h p
    have f := transfer_endpoints A B (fun a b => (dual a b).mp) h locB p
    have g := transfer_endpoints B A (fun a b => (dual a b).mp)
      (fun j i => ⟨(h i j).2,(h i j).1⟩) locA p
    exact ⟨⟨f.1,g.1⟩,⟨f.2,g.2⟩⟩

#print axioms transfer_endpoints
#print axioms recognize_endpoints
#print axioms equal_name_minimal
end BandNames
