set_option autoImplicit false
namespace ObservationAction0541
universe u v w
variable {A : Type u} {I : Type v} {T : Type w}
/-- A word records composed contexts. No chronology is asserted of A. -/
def run (G : I → A → A) : List I → A → A
  | [], x => x
  | i::is, x => run G is (G i x)
def Below (G : I → A → A) (Test : T → A → Prop) (x y : A) : Prop :=
  ∀ is t, Test t (run G is x) → Test t (run G is y)
theorem refl {G : I → A → A} {P : T → A → Prop} (x : A) : Below G P x x :=
  fun _ _ h => h
theorem trans {G : I → A → A} {P : T → A → Prop} {x y z : A}
    (h : Below G P x y) (k : Below G P y z) : Below G P x z :=
  fun w t p => k w t (h w t p)
theorem invariant {G : I → A → A} {P : T → A → Prop} {x y : A}
    (h : Below G P x y) (i : I) : Below G P (G i x) (G i y) :=
  fun w t p => h (i::w) t p
theorem greatest {G : I → A → A} {P : T → A → Prop} {R : A → A → Prop}
    (h : ∀ i x y, R x y → R (G i x) (G i y))
    (obs : ∀ t x y, R x y → P t x → P t y) {x y : A} (r : R x y) :
    Below G P x y := by
  have Rrun (l : List I) : ∀ a b, R a b → R (run G l a) (run G l b) := by
    induction l with
    | nil => exact fun _ _ H => H
    | cons i l ih => exact fun a b H => ih _ _ (h i a b H)
  exact fun w t p => obs t _ _ (Rrun w x y r) p
theorem principalTests {G : I → A → A} {R : A → A → Prop}
    (reflR : ∀ x, R x x) (transR : ∀ x y z, R x y → R y z → R x z)
    (stable : ∀ i x y, R x y → R (G i x) (G i y)) {x y : A} :
    Below G R x y ↔ R x y :=
  ⟨fun h => h [] x (reflR x),
   fun h => greatest stable (fun t a b r p => transR t a b p r) h⟩
#print axioms invariant
#print axioms greatest
#print axioms principalTests
end ObservationAction0541
