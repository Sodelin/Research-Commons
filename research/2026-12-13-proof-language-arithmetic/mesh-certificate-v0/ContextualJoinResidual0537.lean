import ContextualMarks0528
set_option autoImplicit false
namespace ContextualJoinResidual0537
open ContextualMarks0528 (Ctx trans join)
universe u v
variable {A : Type u} {T : Type v}
theorem derivedJoin {j : A → A → A} {P : T → A → Prop}
    (L : ∀ x y, Ctx j P x (j x y)) (R : ∀ x y, Ctx j P y (j x y))
    (C : ∀ x, Ctx j P (j x x) x) (x y : A) :
    Ctx j P x (j x y) ∧ Ctx j P y (j x y) ∧
      ∀ z, Ctx j P x z → Ctx j P y z → Ctx j P (j x y) z :=
  ⟨L x y,R x y,fun z hx hy => trans (join hx hy) (C z)⟩
theorem totalRightResidualCollapses {j : A → A → A} {P : T → A → Prop}
    (L : ∀ x y, Ctx j P x (j x y))
    (res : ∀ a b, ∃ r, ∀ x, Ctx j P (j a x) b ↔ Ctx j P x r) :
    ∀ a b, Ctx j P a b := by
  intro a b
  obtain ⟨r,R⟩ := res a b
  exact trans (L a r) ((R r).mpr (fun _ _ h => h))
#print axioms derivedJoin
#print axioms totalRightResidualCollapses
end ContextualJoinResidual0537
