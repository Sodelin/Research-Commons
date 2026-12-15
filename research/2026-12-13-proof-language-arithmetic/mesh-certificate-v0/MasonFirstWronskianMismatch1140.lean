import CoefficientPole
set_option autoImplicit false
namespace CoefficientPole.MasonWronskian
open CoefficientPole
variable {C : Type} {A : Rules C} {p q : Series C} {i j k n : Nat}

/-- Keep the two Wronskian sides instead of selecting a subtraction
    representation. This is the Euler Wronskian, i.e. the ordinary
    Wronskian with one additional origin factor. -/
def Balanced (A : Rules C) (p q : Series C) (n : Nat) :=
  A.eq (mul A (euler A p) q n) (mul A p (euler A q) n)

theorem below (P : Vanish A p i) (Q : Vanish A q j) (klt : k<i+j) :
    Balanced A p q k :=
  A.equalZeros ((leading (vanishE P) Q).1 _ klt) ((leading P (vanishE Q)).1 _ klt)

/-- The product's leading coefficient is the common carrier.
    The only remaining comparison is the multiplicity-weight index. -/
theorem at_lead (P : Vanish A p i) (Q : Vanish A q j)
    (nz : ¬A.Z (A.prod (p i) (q j))) :
    Balanced A p q (i+j) ↔ i=j := by
  have l := A.chain (leading (vanishE P) Q).2 (A.eLeft i (p i) (q j))
  have r := A.chain (leading P (vanishE Q)).2 (A.eRight j (p i) (q j))
  constructor
  · intro b
    exact A.faithful nz (A.chain (A.sym l) (A.chain b r))
  · intro e
    exact A.chain l (A.chain (show A.eq (A.wt i (A.prod (p i) (q j)))
      (A.wt j (A.prod (p i) (q j))) from e.symm ▸ A.refl _) (A.sym r))

def FirstMismatch (A : Rules C) (p q : Series C) (n : Nat) :=
  (∀ k, k<n → Balanced A p q k) ∧ ¬Balanced A p q n

/-- Unequal certified orders force a precise first disagreement;
    no existential choice of a later test is used. -/
theorem first (P : Vanish A p i) (Q : Vanish A q j)
    (nz : ¬A.Z (A.prod (p i) (q j))) (distinct : i≠j) :
    FirstMismatch A p q (i+j) :=
  ⟨fun _ h=>below P Q h,fun h=>distinct ((at_lead P Q nz).mp h)⟩

theorem first_index_unique (a : FirstMismatch A p q k)
    (b : FirstMismatch A p q n) : k=n := by
  rcases Nat.lt_trichotomy k n with h|h|h
  · exact False.elim (a.2 (b.1 k h))
  · exact h
  · exact False.elim (b.2 (a.1 n h))

/-- Equal witnessed orders cancel through the nominal leading slot,
    even if their product happens to vanish. -/
theorem matching_orders (P : Vanish A p i) (Q : Vanish A q i) :
    ∀ k, k<i+i+1 → Balanced A p q k := by
  intro k K
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ K) with h|h
  · exact below P Q h
  · subst k
    have l := A.chain (leading (vanishE P) Q).2 (A.eLeft i (p i) (q i))
    have r := A.chain (leading P (vanishE Q)).2 (A.eRight i (p i) (q i))
    exact A.chain l (A.sym r)

#print axioms matching_orders
#print axioms below
#print axioms at_lead
#print axioms first
#print axioms first_index_unique
end CoefficientPole.MasonWronskian
