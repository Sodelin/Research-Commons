set_option autoImplicit false
namespace ExpressivePreservation0555
universe u
variable {W : Type u}
def Up (R : W → W → Prop) (P : W → Prop) : Prop :=
  ∀ x y, R x y → P x → P y
def Induced (F : (W → Prop) → Prop) (x y : W) : Prop :=
  ∀ P, F P → P x → P y
def Meet (F : (W → Prop) → Prop) : Prop :=
  ∀ T : (W → Prop) → Prop, (∀ P, T P → F P) →
    ∃ Q, F Q ∧ ∀ x, Q x ↔ ∀ P, T P → P x
def Join (F : (W → Prop) → Prop) : Prop :=
  ∀ T : (W → Prop) → Prop, (∀ P, T P → F P) →
    ∃ Q, F Q ∧ ∀ x, Q x ↔ ∃ P, T P ∧ P x
def Expressive (R : W → W → Prop) (F : (W → Prop) → Prop) : Prop :=
  (∀ P, F P → Up R P) ∧
    (∀ P, Up R P → ∃ Q, F Q ∧ ∀ x, Q x ↔ P x)
theorem characterize {R : W → W → Prop} {F : (W → Prop) → Prop}
    (reflexive : ∀ x, R x x) (transitive : ∀ x y z, R x y → R y z → R x z) :
    Expressive R F ↔ (∀ x y, Induced F x y ↔ R x y) ∧ Meet F ∧ Join F := by
  constructor
  · intro H
    have same (x y : W) : Induced F x y ↔ R x y := by
      refine ⟨?_,fun r P p => H.1 P p x y r⟩
      intro h
      obtain ⟨Q,q,e⟩ := H.2 (R x) (fun _ _ b a => transitive _ _ _ a b)
      exact (e y).mp (h Q q ((e x).mpr (reflexive x)))
    refine ⟨same, ?_, ?_⟩
    · intro T sub
      exact H.2 (fun x => ∀ P, T P → P x) (fun x y r Hx P t =>
        (same x y).mpr r P (sub P t) (Hx P t))
    · intro T sub
      exact H.2 (fun x => ∃ P, T P ∧ P x) (fun x y r ⟨P,t,h⟩ =>
        ⟨P,t,(same x y).mpr r P (sub P t) h⟩)
  · intro ⟨same,meet,j⟩
    refine ⟨fun P h x y r => (same x y).mpr r P h,?_⟩
    intro P H
    let T : (W → Prop) → Prop := fun Q => F Q ∧ ∃ a, P a ∧ ∀ y, Q y ↔ R a y
    obtain ⟨Q,q,e⟩ := j T (fun _ t => t.1)
    refine ⟨Q,q,fun x => ⟨?_,?_⟩⟩
    · intro h
      obtain ⟨L,⟨_,a,pa,er⟩,lx⟩ := (e x).mp h
      exact H a x ((er x).mp lx) pa
    · intro h
      obtain ⟨L,k,lr⟩ := meet (fun V => F V ∧ V x) (fun _ t => t.1)
      have E (y : W) : L y ↔ R x y :=
        (lr y).trans ⟨fun z => (same x y).mp (fun V f v => z V ⟨f,v⟩),
          fun r V ⟨f,v⟩ => (same x y).mpr r V f v⟩
      exact (e x).mpr ⟨L,⟨k,x,h,E⟩,(E x).mpr (reflexive x)⟩
#print axioms characterize
end ExpressivePreservation0555
