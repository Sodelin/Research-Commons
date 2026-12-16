import FitConsequences0505
set_option autoImplicit false
namespace FitRefutation0510
open FitConsequences0505 (Possible Forced Consistent)
universe u
variable {W : Type u} {C P : W → Prop}
theorem exactNegative :
    (¬ Possible C (fun x => ¬P x)) ↔ Forced C (fun x => ¬¬P x) :=
  ⟨fun n x c np => n ⟨x,c,np⟩,
   fun n ⟨x,c,np⟩ => n x c np⟩
theorem forceStable (stable : ∀ x, C x → (¬¬P x) → P x) :
    (¬ Possible C (fun x => ¬P x)) ↔ Forced C P :=
  ⟨fun n x c => stable x c (exactNegative.mp n x c),
   fun f ⟨x,c,np⟩ => np (f x c)⟩
theorem forceNegative {Q : W → Prop} :
    (¬ Possible C (fun x => ¬¬Q x)) ↔ Forced C (fun x => ¬Q x) :=
  forceStable (fun _ _ nnn q => nnn (fun nq => nq q))
theorem forcedFromCover {I : Type u} {Piece : I → W → Prop}
    (cover : ∀ x, C x → ∃ i, Piece i x)
    (n : ∀ i, ¬ Possible (fun x => C x ∧ Piece i x) (fun x => ¬ P x))
    (stable : ∀ x, C x → (¬¬P x) → P x) : Forced C P :=
  forceStable stable |>.mp (fun ⟨x,c,np⟩ =>
    let ⟨i,p⟩ := cover x c; n i ⟨x,⟨c,p⟩,np⟩)
theorem forcedWitness {A : Type u} {R : W → A → Prop}
    (h : Forced C (fun x => ∃ y, R x y)) (c : Consistent C) :
    ∃ x y, C x ∧ R x y :=
  let ⟨x,p⟩ := c; let ⟨y,r⟩ := h x p; ⟨x,y,p,r⟩
#print axioms exactNegative
#print axioms forceStable
#print axioms forcedFromCover
#print axioms forcedWitness
end FitRefutation0510
